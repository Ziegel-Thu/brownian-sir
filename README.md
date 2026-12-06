# Brownian SIR survival

*Survival of the Brownian SIR epidemic at small removal rates*.

[Read the R2 manuscript (PDF)](brownian_sir_R2.pdf) · [LaTeX source](brownian_sir_R2.tex)

Research draft R2, dated 24 November 2026. This repository contains the manuscript
and its typesetting source. It does not include a Lean formalization.

## Build

With TeX Live and latexmk installed, run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build brownian_sir_R2.tex
```

The supplied PDF and TeX are unchanged from the R2 manuscript.

## Lean 源码与验证记录

[Lean 工程说明](lean/README.md)包含验证入口、工具链和验收范围。源码、依赖锁及原包验证记录保存在 `lean/`。此处收录所提供的已验证源码包；上传时核对了 SHA256 清单，未在本机重新编译。
