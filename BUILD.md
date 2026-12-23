# Rebuild the two preprints

Both papers use the official JMLR style in preprint mode. This layout implies no submission, acceptance or endorsement by the journal.

| Paper | Current source | Output |
|---|---|---|
| Strict decrease of shallow-network risk without attainment | [Note.tex](Note.tex) | [JR313.pdf](JR313.pdf) |
| Strict improvement of shallow network approximation without attainment | [OP1239Q1.tex](OP1239Q1.tex) | [OP1239Q1.pdf](OP1239Q1.pdf) |

## Build and check

Use a fresh copy of the repository, Python 3.11 or later and [Tectonic](https://tectonic-typesetting.github.io/) on PATH. The tested versions are Python 3.12.14 and Tectonic 0.17.0. The PDF checks use the Python packages pinned in [requirements.txt](requirements.txt). Lean is independent of the PDF build.

Run these commands in the repository root. A build replaces each corresponding PDF only after that paper compiles successfully. Check the distributed files against [SHA256SUMS](SHA256SUMS) before rebuilding.

```sh
python -m pip install -r requirements.txt
python -B build.py --fetch-style
python -B check_pdf.py
```

The first build can download the official style and missing TeX resources. Once the style and TeX cache are present, use `python -B build.py --cached` for an offline build. To rebuild only one paper, give the source name, for example `python -B build.py Note.tex --cached`. To inspect one PDF, run `python -B check_pdf.py JR313.pdf`.

The build uses a fixed default `SOURCE_DATE_EPOCH` of 1797984000 (2026-12-23 UTC). The checksums identify the distributed files. Engine versions, fonts, environment overrides and TeX resources may affect the bytes of a local rebuild. The checker looks for missing metadata, populated author fields, layout problems, unembedded fonts, blank pages and missing page numbers. Inspect all rendered pages as well. The [Lean verification instructions](README.md#reproduce-the-checks) describe the mathematical checks.

## Official style

Use the unmodified [jmlr2e.sty](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) from [JmlrOrg/jmlr-style-file at f413f638](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty). Both sources load `\usepackage[preprint]{jmlr2e}`. The style is not bundled. The flag `--fetch-style` retrieves it only when missing and verifies the SHA-256 before saving it. For manual setup, save the linked raw file next to both sources with LF line endings. Every build checks the same digest.

```text
a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3  jmlr2e.sty
```

The style retains its upstream notices. The build and check helpers were adapted from the AI4Math 2.0 manuscript kit for these two filenames, a pinned style download and a fixed build date. The [starter and helper license](STYLE-LICENSE) and the [project's license scope](README.md#licenses-and-attribution) apply separately. The original [Typst](OP1239Q1.typ) and [Markdown](OP1239Q1.md) files document the earlier version of the second note. The current PDF is built from LaTeX.
