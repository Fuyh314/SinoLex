# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-12-13

### Added
- **Core Layer (`SinoLex.Core`)**:
  - `Deontic.lean`: Basis-point (`Bps`) integer arithmetic, Chinese statutory hierarchy (`LegalRank`), delegation validity (`isValidLowerRankExemption`), and deontic conflict operators (`DeonticStatus`, `NormConflict`).
  - `Search.lean`: Polymorphic bounded BFS state-space explorer (`bfsFind`, `runTrace`) with kernel-verified soundness theorem `bfsFind_sound`.
- **Statutes Layer (`SinoLex.Statutes`)**:
  - `SecuritiesLaw.lean`: Formalization of Articles 44, 63, and 65 of the PRC Securities Law (2019).
  - `CSRC224_ShareReduction.lean`: Clause-by-clause faithful formalization of CSRC Order No. 224 (2024 Share Reduction Rules).
  - `CrossDomain_Models.lean`: Cross-statutory models spanning Company Law (2023), Securities Law (2019), Securities Investment Fund Law (2015), Futures and Derivatives Law (2022), Enterprise Bankruptcy Law, State Council 2025 IPO Intermediary Fee Rules, and CSRC Orders No. 216/224/226.
- **Properties & Audit Layer (`SinoLex.Properties`, `SinoLex.Audit`)**:
  - `RegulatoryIntents.lean` & `CSRC224_Audit.lean`: 5 verified CSRC 224 loopholes and 2 verified defenses (divorce anti-bypass Art. 16 & hierarchy compliance Art. 29).
  - `CSRC224_AutoSearch.lean`: Multi-step state machine automated BFS loophole discovery + exhaustive zero-loophole proof for divorce transfers.
  - `FullDomain_Top10_Audit.lean`: Top 10 severe cross-statute vulnerabilities across China's securities legal system.
  - `Subsystem1` – `Subsystem5`: Five coupled domain closed-loop audit suites implementing CEGAR false-positive triage (eliminating 6 mathematical/single-law false positives and kernel-proving 16 true cross-statute vulnerabilities).
- **CLI & CI**:
  - Interactive CLI executable (`lake exe sinolex`) with `--summary`, `--auto`, `--sub1`, `--all`, and `--help`.
  - GitHub Actions CI workflow enforcing clean builds, CLI execution, and zero `sorry` / zero custom `axiom` integrity checks via `scripts/check_proofs.py`.
