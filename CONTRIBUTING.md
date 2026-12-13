# 贡献指南 (Contributing Guide)

欢迎法学研究者、金融合规从业者与 Lean 4 / 形式化方法开发者共同完善 **SinoLex**！

## 参与贡献的 4 种主要方式

1. **CEGAR 假阳性反馈（最有价值）**：如果您发现本仓库已证明的某条漏洞在现实中其实被现行**交易所实施细则、监管问答或上位法补充规定**完全拦截，请提交 [False Positive Issue](.github/ISSUE_TEMPLATE/false-positive-report.md)，附带官方条款原文。我们将把该规则补入状态机并验证原反例归零。
2. **新增法规形式化**：对新的证监会部门规章、交易所自律规则或司法解释进行 Lean 4 逐条建模。
3. **修法补丁验证（Patch Verification）**：为已发现的漏洞编写“拟修订条文版本”，并用 Lean 4 证明打上补丁后漏洞彻底消失且不引入新的跨法死锁。
4. **增强搜索与证明基础设施**：例如扩展状态空间搜索器、增加符号化 SMT 接口或完善中英双语文档。

---

## 形式化建模核心铁律

为了确保本仓库在学术与工程上都站得住脚，所有代码提交必须遵守以下原则：

### 1. 忠实翻译原则（Faithful Statutory Translation）
* `Statutes/` 层的代码必须**严格忠实于现行官方原件**（全国人大国家法律法规数据库 `flk.npc.gov.cn`、中国政府网国家规章库、中国证监会官网 `csrc.gov.cn`）。
* **严禁擅自“替立法者补写条款”**：如果法条原文在某处存在遗漏或算术边界未定义，必须如实建模，不得在 `Statutes/` 层悄悄修补；拟议修法补丁应放在独立的 `Patches/` 或 `Audit/` 对比定理中。
* 在每个 `def` / `structure` 的文档注释（`/-- ... -/`）中必须清晰标注**法规名称、修订年份及具体条款编号**。

### 2. 开放织构显式建模（Explicit Open Texture）
* 对于“以其他方式变相减持”“明显不具备回购能力”“正当理由”等依赖行政/司法自由裁量的兜底条款，必须显式建模为独立的布尔标志位或参数（例如 `antiAvoidanceInvoked : Bool`），不得在模型中直接隐藏。

### 3. 精确整数算术（No Floats）
* 所有股权比例、费率、清偿率统一使用基点（`Bps`, `10000 = 100%`）或整数万元/分计算，避免浮点数精度误差，确保结论可用于 `decide` 与 `omega` 内核证明。

### 4. 零 `sorry`、零自定义 `axiom`、零警告
* 所有提交必须满足：
  ```bash
  lake build
  python3 scripts/check_proofs.py
  lake exe sinolex --all
  ```
  以上三条命令均退出码为 `0`，且构建日志中不得出现任何 `warning`、`sorry`、`admit` 或自定义 `axiom`。

---

## 提交流程

1. Fork 本仓库并从 `main` 拉取特性分支（如 `feat/sse-reduction-rules` 或 `cegar/sub1-refine`）。
2. 按规范编写 Lean 4 模型、定理及对应文档（如涉及新发现或假阳性排除，请同步更新 `docs/AUDIT_REPORT.md` 与 `docs/STATUTES_SOURCES.md`）。
3. 本地跑通全部 3 条校验命令后，按 PR 模板提交 Pull Request。
