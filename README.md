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
