# SinoLex

**面向中国大陆成文法（首期聚焦证券监管体系）的 Lean 4 形式化验证、多步状态机自动漏洞穷举与 CEGAR 假阳性分诊审计框架**

[English README](README_EN.md) · [详细审计报告](docs/AUDIT_REPORT.md) · [架构与方法论](docs/ARCHITECTURE.md) · [官方法规溯源清单](docs/STATUTES_SOURCES.md) · [贡献指南](CONTRIBUTING.md)

[![Lean 4 CI](https://github.com/Fuyh314/SinoLex/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Fuyh314/SinoLex/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![Zero Sorry](https://img.shields.io/badge/Proofs-0%20sorry%20%7C%200%20axioms-brightgreen.svg)](scripts/check_proofs.py)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-orange.svg)](LICENSE)

---

## 项目简介

与常见的“法律计算器 / Rules as Code”不同，**SinoLex**（*Sino-* 中国 + *Lex* 法律）将**形式化方法（Formal Methods）**与**红队安全审计（Red-Teaming）**引入中国大陆成文法与证券监管体系：

1. **零浮点、零 `sorry` 的 Lean 4 内核验证**：基于 Lean 4.36.0 纯标准库构建（无 `Mathlib` 重依赖，几十秒即可完整编译），所有比例采用整数基点（`Bps`, `10000 = 100%`），所有核心安全结论与漏洞反例均由 Lean 4 内核严格证明。
2. **形式化验证的通用有界 BFS 搜索引擎（`Core/Search.lean`）**：项目不仅用 BFS 自动搜索多步合法绕道路径，还在 Lean 内核中证明了搜索引擎自身的正确性定理 **`bfsFind_sound`**——任何搜出的轨迹都严格满足每一步单步合法性并达到目标态。
3. **CEGAR 假阳性分诊（区分“数学漏洞”与“现实漏洞”）**：显式引入**经济账本**（原始受限股净减少、净现金流、短线归入没收额）与**跨法层级叠加开关**，自动演示如何过滤无经济意义的刷量路径和单法误报，只保留同时满足“跨法合法 ＋ 现实有利可图”的硬漏洞。
4. **覆盖中国大陆证券监管全链路（5 大业务闭环）**：联合建模《证券法》《公司法》《证券投资基金法》《期货和衍生品法》《企业破产法》、国务院行政法规、最高法/最高检司法解释及证监会最新部门规章（第 203–235 号令）。

> **核心统计**：`16` 个 Lean 文件、`58` 条机器证明定理（`50` 个 Lake 编译目标 `0 errors / 0 warnings / 0 sorry / 0 custom axioms`）；自动筛除 **6 类**数学/单法假阳性，Lean 内核严格证明 **16 条**跨法真实漏洞与规范冲突，以及 **2 条**防线严密性正例证明。

---

## 系统架构

```mermaid
flowchart TD
    A["官方法规原文层<br/>法律 / 行政法规 / 司法解释 / 证监会令 (48部)"] --> B["Statutes 层<br/>逐条忠实翻译（不替立法者脑补修补）"]
    C["Core 底座层<br/>Deontic 位阶与道义逻辑 + Search (bfsFind_sound)"] --> B
    B --> D["Properties 层<br/>监管意图与规范一致性不变式"]
    B --> E["Audit 自动搜索层<br/>多步状态机 BFS 穷举 + 经济账本"]
    D --> E
    E --> F{"CEGAR 假阳性分诊"}
    F -- "无经济动机 / 漏建上位法" --> G["筛除假阳性 (6 类)<br/>补入上位法后复搜归零"]
    F -- "跨法合法 + 经济理性" --> H["内核定理证明 (16 条真漏洞)<br/>+ 防线穷举安全证明 (0 漏洞)"]
```

### 目录结构

```text
.
├── SinoLex.lean                         # 库入口
├── Main.lean                            # 命令行审计报告生成器
├── lakefile.toml / lean-toolchain       # Lake 工程与 Lean 4.36.0 版本锁定
├── SinoLex/
│   ├── Core/
│   │   ├── Deontic.lean                 # 基点算术、立法法位阶、道义模态与规范冲突
│   │   └── Search.lean                  # 通用有界 BFS 搜索引擎 + bfsFind_sound 正确性证明
│   ├── Statutes/
│   │   ├── SecuritiesLaw.lean           # 《证券法》(2019) 第44/63/65条形式化与性质证明
│   │   ├── CSRC224_ShareReduction.lean  # 证监会第224号令(2024 减持办法)逐条忠实形式化
│   │   └── CrossDomain_Models.lean      # 全领域跨法交互模型（公司法/基金法/期货法/216/226号令等）
│   ├── Properties/
│   │   └── RegulatoryIntents.lean       # 监管安全意图不变式
│   └── Audit/
│       ├── CSRC224_Audit.lean           # 第224号令 5 个单点漏洞证明 + 2 条防线正例证明
│       ├── CSRC224_AutoSearch.lean      # 第224号令多步状态机自动穷举（3条绕道链 + 离婚0漏洞穷举）
│       ├── FullDomain_Top10_Audit.lean  # 全证券领域 Top 10 最严重跨法漏洞证明套件
│       ├── Subsystem1_EquityTrading.lean                # 闭环1：股权变动/短线/举牌/减持
│       ├── Subsystem2_GovernanceDisclosureInsider.lean  # 闭环2：公司治理/信披/内幕交易
│       ├── Subsystem3_IPOAndIntermediaries.lean         # 闭环3：IPO注册与中介收费
│       ├── Subsystem4_FraudRemedies.lean                # 闭环4：欺诈追责与投资者赔付
│       └── Subsystem5_FundsDerivativesBankruptcy.lean   # 闭环5：基金/场外衍生品/破产隔离
├── docs/
│   ├── ARCHITECTURE.md                  # 架构设计与学术谱系对比
│   ├── AUDIT_REPORT.md                  # 16 条真漏洞 + 6 类假阳性完整审计报告
│   └── STATUTES_SOURCES.md              # 48 部官方法规与证监会令溯源清单
├── scripts/
│   └── check_proofs.py                  # CI 静态审计脚本（强制 0 sorry / 0 custom axiom）
└── .github/workflows/lean_action_ci.yml # GitHub Actions 自动编译与内核校验
```

---

## 快速开始

### 1. 环境准备

只需安装 Lean 4 版本管理器 [`elan`](https://github.com/leanprover/elan)（无需安装 `Mathlib`）：

```bash
# macOS / Linux
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh

# Windows (PowerShell)
curl.exe -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
powershell -ExecutionPolicy Bypass -File elan-init.ps1
```

### 2. 编译并验证全部定理（约 10–30 秒）

```bash
git clone https://github.com/Fuyh314/SinoLex.git
cd SinoLex

# 编译并由 Lean 4 内核校验所有定理（要求 0 errors, 0 warnings）
lake build

# 验证无任何 sorry / admit / custom axiom
python3 scripts/check_proofs.py
```

### 3. 运行审计报告 CLI

```bash
# 输出 5 大业务闭环总览报告
lake exe sinolex

# 输出总览 + 全部多步状态机自动搜索与假阳性分诊轨迹
lake exe sinolex --all

# 查看其他子命令（--auto, --sub1, --help）
lake exe sinolex --help
```

---

## 审计结果总览（5 大业务闭环）

完整的条文原文对照与数学反例说明见 [docs/AUDIT_REPORT.md](docs/AUDIT_REPORT.md)。

| 业务闭环 | 联合审计法规 | 筛除的数学/单法假阳性（CEGAR 精化验证） | 内核证明的跨法真实漏洞/冲突 |
| --- | --- | --- | --- |
| **1. 股权变动与减持** | 《证券法》44/63/65 条 × 第 224 号令 | ① 无经济理性刷量（受限股 0 减少、净亏税费）<br>② 接入《证券法》第 44 条后，二级市场短线套利归零 | **4 条**：破发期协议转 B 180 天套现；第 44 条“卖破 5% 退圈再低买”；第 63 条第 1 款次日抢筹窗口；第 13 条第 2 款退大股东漏第 8 条 |
| **2. 治理、信披与内幕** | 《公司法》121 条 × 《证券法》51/53/80/82 条 × 第 226 号令 × 2026 内幕司法解释 | 接入 2026 两高司法解释第 6 条（动议即进入敏感期）后，动议期抢跑归零 | **3 条**：取消监事会后跨法兼容配置为空集且审核缩水；第 226 号令 2 交易日“及时”延迟窗口；第 59 条弃权+异议罚则边界 |
| **3. IPO 与中介收费** | 《证券法》181 条 × 第 205 号令 × 2025 国务院 IPO 中介收费规定 | 接入 2025 新规第 6/7 条后，保荐与审计结果挂钩对赌合约归零 | **3 条**：第 8 条漏写律师事务所结果挂钩禁令；固定/轻度递减承销费率仍激励高价超募；第 181 条发行前/后 100 倍惩罚悬崖 |
| **4. 欺诈追责与赔付** | 《证券法》85/93/181/220 条 × 2022 虚假陈述司法解释 × 第 216 号令 | 接入《证券法》第 220 条民事优先后，行政罚款抽干赔付池路径归零 | **3 条**：第 216 号令仍持股者领光现金池挤出已割肉散户；空壳“明显无力回购”豁免悖论；第 12 条并购重组切断交易因果抗辩 |
| **5. 基金、衍生品与破产** | 《基金法》17/87 条 × 《证券法》40 条 × 2023 私募条例 × 《期货和衍生品法》37 条 × 《企业破产法》18 条 | 接入 2023 私募条例第 18 条后，单项目拆 3 只绕 200 人路径归零 | **3 条**：持公募牌照券商资管员工炒股规范直接冲突；双边场外衍生品缺第 37 条破产豁免致“挑樱桃”额外净损；2017 旧条例与 2022 新法双轨冲突 |

同时，项目也在 `CSRC224_Audit.lean` 与 `CSRC224_AutoSearch.lean` 中给出了 **2 条严密防线的正例证明**：
* **第 16 条离婚/分立防绕道**：全状态空间 4 步穷举证明不存在任何合法绕道路径（`kernel_verified_divorce_exhaustively_safe`），且对任意月数 `∀ m : Nat` 证明超额减持必然被拦（`audit_verified_divorce_cannot_bypass`）。
* **第 29 条第 2 款位阶合规**：证明部门规章豁免《证券法》第 44 条具备上位法明文授权接口，不构成越权（`audit_verified_art29_no_hierarchy_conflict`）。

---

## 学术背景与相关工作

本项目的设计理念汲取并融合了计算法学与形式化验证领域的多项前沿研究（详见 [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md)）：

* **Catala**（Denis Merigoux et al., Inria, ICFP 2021）与 **Sarah Lawsky**：成文法默认逻辑与文学编程范式；
* **LegalLean** / **`jp-law-lean`** / **`lean-ritsuryo`**：基于 Lean 4 依值类型的成文法形式化与开放织构边界建模；
* **STEALTH**（Erik Hemberg & Una-May O'Reilly, MIT CSAIL）：基于多步交易序列搜索的自动税法避税漏洞发现；
* **Imandra**（Grant Passmore）：证券交易系统与金融监管规则的形式化反例生成与状态空间分解。

---

## 免责声明（Legal Disclaimer）

1. 本项目属于**计算机法学（Computational Law）与形式化方法（Formal Methods）学术及技术研究**，旨在探索使用交互式定理证明器对金融立法规章进行逻辑一致性审计与条文缺陷检测。
2. 本项目所有模型、定理及审计结论**仅反映特定形式化假设与字面条文逻辑下的数学推导结果，不构成任何法律意见、合规咨询、投资建议或交易/规避监管指引**。
3. 现实执法中存在交易所自律细则、监管问答、窗口指导及《证券法》/部门规章的兜底反规避条款（如第 224 号令第 28 条）；如您发现某条结论已被其他现行细则拦截，欢迎通过 [False Positive Issue 模板](.github/ISSUE_TEMPLATE/false-positive-report.md) 提交法规依据，帮助本仓库完成新一轮 CEGAR 模型精化。

---

## 开源协议

本项目基于 [Apache License 2.0](LICENSE) 开源。引用本项目请使用根目录下的 [CITATION.cff](CITATION.cff)。
