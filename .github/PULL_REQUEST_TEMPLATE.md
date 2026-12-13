## 变更摘要 (Summary)
<!-- 简要说明本 PR 新增的法条形式化、模型精化（CEGAR）或漏洞证明 -->

## 法规依据与原文锚定 (Statutory Provenance)
- **涉及法规与文号**：
- **官方原文链接**：
- **对应条款编号**：

## 贡献检查清单 (Checklist)
- [ ] 已严格忠实翻译官方原文，未擅自“替立法者补写条款”
- [ ] 已显式标注开放织构/兜底自由裁量开关（如第 28 条反规避条款）
- [ ] 本地运行 `lake build` 达到 **0 errors, 0 warnings**
- [ ] 本地运行 `python3 scripts/check_proofs.py` 确认 **0 `sorry`, 0 `admit`, 0 custom `axiom`**
- [ ] 本地运行 `lake exe sinolex --all` 输出正常
- [ ] 如涉及新漏洞或假阳性筛除，已同步更新 `docs/AUDIT_REPORT.md`
