# SinoLex

**Formal Verification, Automated Multi-Step Loophole Auditing, and CEGAR False-Positive Triage for Chinese Financial & Securities Regulations in Lean 4**

[中文 README](README.md) · [Detailed Audit Report (ZH)](docs/AUDIT_REPORT.md) · [Architecture & Methodology](docs/ARCHITECTURE.md) · [Statutory Provenance](docs/STATUTES_SOURCES.md) · [Contributing](CONTRIBUTING.md)

[![Lean 4 CI](https://github.com/Fuyh314/SinoLex/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Fuyh314/SinoLex/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Zero Sorry](https://img.shields.io/badge/Proofs-0%20sorry%20%7C%200%20axioms-brightgreen.svg)](scripts/check_proofs.py)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-orange.svg)](LICENSE)

---

## Overview

Rather than treating legal formalization solely as a deterministic calculator (*Rules as Code*), **SinoLex** (*Sino-* + *Lex*) applies **interactive theorem proving (Lean 4)** and **formal red-teaming** to Mainland China's multi-tier securities regulatory system:

1. **Zero-`sorry`, Zero-`Mathlib` Lean 4 Kernel Verification**: Built purely on Lean 4.36.0 core (compiles in ~15 seconds), using exact basis-point integer arithmetic (`Bps`, `10000 = 100%`) to avoid floating-point drift. Every safety invariant and counterexample is machine-checked by the Lean 4 kernel.
2. **Formally Verified Bounded BFS Explorer (`Core/Search.lean`)**: Multi-step bypass paths are discovered automatically via a polymorphic bounded BFS engine whose soundness is itself proven inside Lean 4 (`theorem bfsFind_sound`): every returned trace is guaranteed to execute validly step-by-step from the initial state and satisfy the target predicate.
3. **CEGAR False-Positive Triage (Mathematical vs. Real-World Loopholes)**: Combines explicit **economic ledgers** (net outflow of restricted pre-IPO shares, net cash flow after transaction costs, statutory disgorgement) with **cross-statute refinement switches**. Demonstrates how economically irrational paths and single-statute false alarms are systematically eliminated, leaving only economically viable cross-statute loopholes.
4. **Full-Domain Securities Coverage (5 Coupled Subsystems)**: Models interactions across National Laws (*Securities Law*, *Company Law*, *Securities Investment Fund Law*, *Futures and Derivatives Law*, *Enterprise Bankruptcy Law*), State Council Regulations, Supreme People's Court / Procuratorate Judicial Interpretations, and official CSRC Departmental Rules (Orders No. 203–235).

> **Verification Summary**: `16` Lean files, `58` machine-checked theorems (`50` Lake build jobs, `0 errors`, `0 warnings`, `0 sorry`, `0 custom axioms`). Eliminates **6 classes** of mathematical/single-statute false positives, proves **16 cross-statute vulnerabilities & conflicts**, and establishes **2 positive defense proofs** (including an exhaustive zero-loophole proof for divorce-transfer restrictions under CSRC Order 224 Art. 16).

---

## Architecture

| Layer | Modules | Responsibility |
| --- | --- | --- |
| **Core** | `Core/Deontic.lean`, `Core/Search.lean` | Basis points (`Bps`), PRC statutory hierarchy (`LegalRank`), deontic conflict operators, and formally verified BFS explorer (`bfsFind_sound`). |
| **Statutes** | `Statutes/SecuritiesLaw.lean`, `Statutes/CSRC224_ShareReduction.lean`, `Statutes/CrossDomain_Models.lean` | Clause-by-clause faithful translations of statutory text without silently patching legislative omissions; explicit flags for catch-all discretion (open texture). |
| **Properties** | `Properties/RegulatoryIntents.lean` | Formalized regulatory safety and cross-statute consistency invariants. |
| **Audit** | `Audit/CSRC224_Audit.lean`, `Audit/CSRC224_AutoSearch.lean`, `Audit/FullDomain_Top10_Audit.lean`, `Audit/Subsystem1..5` | Single-step counterexamples, multi-step automated BFS loophole discovery, CEGAR false-positive triage, and positive defense proofs. |

---

## Quick Start

Install [`elan`](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/Fuyh314/SinoLex.git
cd SinoLex
lake build
python3 scripts/check_proofs.py
lake exe sinolex --all
```

CLI options: `--summary` (default), `--auto` (CSRC Order 224 multi-step BFS traces), `--sub1` (Subsystem 1 false-positive triage traces), `--all`, `--help`.

---

## Summary of Audited Subsystems

1. **Subsystem 1 — Equity Changes, Short-Swing Disgorgement, Block Disclosures & Share Reductions** (*Securities Law* Arts. 44/63/65 × CSRC Order 224):
   - Eliminates 2 false positives (economically irrational wash trading; short-swing arbitrage killed once Art. 44 is composed).
   - Proves 4 true loopholes (negotiated-transfer-to-B + 180-day lockup cash-out under broken IPO/NAV price; Art. 44 drop-below-5% repurchase loophole; Art. 63(1) vs. 63(2) asymmetric cooling-off window; Art. 13(2) omission of Art. 8 investigation freeze).
2. **Subsystem 2 — Corporate Governance, Disclosure & Insider Trading** (*Company Law* 2023 Art. 121 × *Securities Law* 2019 Art. 82 × CSRC Order 226 × 2026 SPC/SPP Insider Trading Interpretation):
   - Eliminates motion-stage front-running false positive once the 2026 Judicial Interpretation Art. 6 is enabled.
   - Proves 3 true issues (empty compatible governance set upon abolishing the supervisory board + narrowed financial-only audit-committee review; 2-trading-day "timely" disclosure window; Art. 59 abstention-plus-disclaimer boundary).
3. **Subsystem 3 — IPO Registration & Intermediary Fees** (*Securities Law* Art. 181 × CSRC Order 205 × 2025 State Council IPO Intermediary Fee Rules):
   - Eliminates sponsor/auditor contingent-fee false positives once 2025 Arts. 6–7 are enabled.
   - Proves 3 true issues (omission of law firms in Art. 8; non-increasing percentage underwriting fees still strictly reward over-raising; 100× pre- vs. post-issuance penalty cliff in Art. 181).
4. **Subsystem 4 — Securities Fraud Remedies & Investor Compensation** (*Securities Law* Arts. 85/93/181/220 × 2022 Misrepresentation Judicial Interpretation × CSRC Order 216):
   - Eliminates administrative-fine crowd-out false positive once Art. 220 civil-priority is enabled.
   - Proves 3 true issues (buyback pool exhaustion crowding out investors who already sold at a loss; hollow-shell "obviously unable to repurchase" exemption paradox; Art. 12 concurrent M&A news causation defense).
5. **Subsystem 5 — Investment Funds, OTC Derivatives & Bankruptcy** (*Fund Law* Arts. 17/87 × *Securities Law* Art. 40 × 2023 Private Fund Reg. Art. 18 × *Futures & Derivatives Law* Art. 37 × *Bankruptcy Law* Art. 18):
   - Eliminates single-project multi-fund 200-investor splitting false positive once 2023 Reg. Art. 18 is enabled.
   - Proves 3 true issues (direct statutory conflict for dual-licensed broker-asset-management public-fund staff; cherry-picking loss on bilateral non-CCP OTC derivatives; dual-track conflict with unrepealed 2017 Futures Regulation).

---

## Related Work

This project draws inspiration from **Catala** (Merigoux et al., ICFP 2021) and Sarah Lawsky's default-logic statutory analysis, **LegalLean** / `jp-law-lean` / `lean-ritsuryo` in Lean 4, **STEALTH** (Hemberg & O'Reilly, MIT CSAIL) on automated multi-step tax-loophole search, and **Imandra** (Passmore) on formal verification of financial market regulations.

---

## Disclaimer & License

This repository is strictly for **academic and technical research in computational law and formal methods**. It does **not** constitute legal advice, regulatory compliance certification, or trading guidance. Licensed under [Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
