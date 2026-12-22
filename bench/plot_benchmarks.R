#!/usr/bin/env Rscript
# Reproducible talos-simd primitive microbenchmark chart (in the Talos style).
# Usage: Rscript bench/plot_benchmarks.R [input_csv] [output_png]

suppressPackageStartupMessages({
  library(ggplot2)
})

args <- commandArgs(trailingOnly = TRUE)
in_csv  <- if (length(args) >= 1) args[1] else "bench/results.csv"
out_png <- if (length(args) >= 2) args[2] else "docs/benchmarks.png"

dir.create(dirname(out_png), showWarnings = FALSE, recursive = TRUE)

df <- read.csv(in_csv, stringsAsFactors = FALSE)
df$workload <- gsub("\\\\n", "\n", df$workload)

impl_levels <- c(
  "Baseline (Scalar / Stdlib)",
  "talos-simd (SWAR 64-bit)",
  "talos-simd (Builder)",
  "talos-simd (Vec16 / BitLogic)",
  "talos-simd (Direct Unboxed)"
)

df$library <- factor(df$implementation, levels = impl_levels)

# Compute speedup relative to Baseline per (panel, workload)
ref <- df[df$implementation == "Baseline (Scalar / Stdlib)", c("panel", "workload", "value")]
names(ref)[3] <- "base_val"
df <- merge(df, ref, by = c("panel", "workload"), sort = FALSE)
df$speedup <- df$value / df$base_val

fmt_val <- function(v, u) {
  ifelse(
    u == "MB/s",
    sprintf("%.0f MB/s", v),
    ifelse(v >= 10, sprintf("%.1f Mops/s", v), sprintf("%.2f Mops/s", v))
  )
}

fmt_speedup <- function(sp, is_base) {
  ifelse(
    is_base,
    "(1.0x)",
    ifelse(sp >= 100, sprintf("(%.0fx)", sp), sprintf("(%.1fx)", sp))
  )
}

df$label <- paste(
  fmt_val(df$value, df$unit),
  fmt_speedup(df$speedup, df$implementation == "Baseline (Scalar / Stdlib)")
)

df$panel <- factor(
  df$panel,
  levels = c("Scan", "Numeric"),
  labels = c(
    "Byte Scanning, Bit-Parallel & UTF-8 Throughput (MB/s, higher is better)",
    "Numeric Formatting & Exact IEEE-754 Parsing Throughput (Mops/s, higher is better)"
  )
)

# Preserve logical workload ordering (top to bottom)
wl_order <- rev(unique(df$workload))
df$workload <- factor(df$workload, levels = wl_order)

palette <- c(
  "Baseline (Scalar / Stdlib)"    = "#94A3B8",
  "talos-simd (SWAR 64-bit)"      = "#38BDF8",
  "talos-simd (Builder)"          = "#0F766E",
  "talos-simd (Vec16 / BitLogic)" = "#2563EB",
  "talos-simd (Direct Unboxed)"   = "#7C3AED"
)

p <- ggplot(df, aes(x = value, y = workload, fill = library)) +
  geom_col(position = position_dodge2(width = 0.86, preserve = "single", padding = 0.08), width = 0.78) +
  geom_text(
    aes(label = label),
    position = position_dodge2(width = 0.86, preserve = "single", padding = 0.08),
    hjust = -0.04,
    size = 2.8,
    color = "#1E293B",
    fontface = "bold"
  ) +
  facet_wrap(~ panel, ncol = 1, scales = "free") +
  scale_fill_manual(values = palette, name = NULL, drop = FALSE) +
  scale_x_continuous(expand = expansion(mult = c(0, 0.30))) +
  guides(fill = guide_legend(nrow = 1, byrow = TRUE)) +
  labs(
    title = "talos-simd — Pure-Haskell 128-bit SIMD, SWAR, UTF-8 & IEEE-754 Primitives (Zero FFI)",
    subtitle = "GHC 10.0.1-rc1 (AArch64 NEON NCG, -O2) on Apple Silicon • Exact equality verified against baseline before timing • Speedup relative to scalar / stdlib",
    x = "Throughput (MB/s in top panel • Mops/s in bottom panel)",
    y = NULL
  ) +
  theme_minimal(base_size = 11) +
  theme(
    plot.background      = element_rect(fill = "#FFFFFF", color = NA),
    panel.background     = element_rect(fill = "#FFFFFF", color = NA),
    panel.grid.major.y   = element_blank(),
    panel.grid.minor     = element_blank(),
    panel.grid.major.x   = element_line(color = "#E2E8F0", linewidth = 0.4),
    strip.text           = element_text(face = "bold", size = 11.2, hjust = 0, color = "#0F172A"),
    strip.background     = element_rect(fill = "#F1F5F9", color = NA),
    plot.title           = element_text(face = "bold", size = 13.0, color = "#0F172A"),
    plot.subtitle        = element_text(size = 8.9, color = "#475569", margin = margin(b = 8)),
    axis.text.y          = element_text(color = "#1E293B", face = "bold", size = 9.0),
    axis.text.x          = element_text(color = "#475569"),
    legend.position      = "top",
    legend.justification = "left",
    legend.text          = element_text(size = 8.6, color = "#1E293B"),
    legend.key.size      = unit(0.42, "cm"),
    plot.margin          = margin(14, 18, 12, 12)
  )

ggsave(out_png, plot = p, width = 11.8, height = 9.8, dpi = 200, bg = "#FFFFFF")
cat("Wrote benchmark chart to:", out_png, "\n")
