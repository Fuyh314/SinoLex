---
name: False Positive / Missing Rule Report (假阳性与漏建细则反馈)
about: 反馈某条审计结论实际上已被现行交易所实施细则、上位法或监管问答拦截（CEGAR 精化输入）
title: "[False Positive] "
labels: ["false-positive", "cegar-refinement"]
---

### 1. 对应的 Lean 定理名称 / 漏洞编号
例如：`verified_real_1_1_broken_price_real_cashout`（或 Top 10 / 闭环编号）

### 2. 拦截该路径的真实现行法规 / 交易所细则 / 监管问答
- **法规名称及发布日期**：
- **具体条款编号**：
- **官方原文链接**（如 `flk.npc.gov.cn`、`csrc.gov.cn`、`sse.com.cn`、`szse.cn`）：

### 3. 条文原文节选
> 在此粘贴相关条款原文

### 4. 建议的模型精化方案
说明应如何将该条款补充进对应状态机的 `step` 函数或 `Statutes/` 模型中，以验证重跑搜索器后该路径归零。
