# 64 点平坦 Walsh 谱的最大仿射秩

**中文** · [English](README.md) · [English proof](PROOF.md)

在二元向量空间中，给 64 个互异频率各赋一个系数 $`+1`$ 或 $`-1`$。如果在每个特征标处，Walsh 和的绝对值都等于 8，那么支撑的最大仿射维数恰为 **14**。这是 Tarannikov 关于 $`4^h`$ 点支撑的猜想在 $`h=3`$ 时的结论。他的定理 2 给出了仿射维数从 6 到 14 的每一维的构造。[原猜想，第 137 页](https://www.mathnet.ru/eng/dm65) · [原论文英译本](https://doi.org/10.1515/156939206778609769)

[证明全文](PROOF-zh.md) · [中文摘要](SUMMARY-zh.md) · [奇支撑秩界](ODD-RANK-zh.md) · [Lean 验证](lean/README-zh.md) · [审查记录](REVIEW-zh.md)

上界来自对平坦整数 Walsh 展开中奇系数支撑的秩估计。奇支撑大小为 32、36、40、44、48 时，其仿射维数分别至多为 8、9、10、11、12。如果秩超过相应上界，对一个仿射独立子集与其余各点之间的差作计数，就能找到一个恰有 2、4 或 6 对点的方向。沿该方向取商保持平坦性，再用一个短二元码的维数界控制从商空间恢复奇支撑时增加的维数。假设存在仿射秩为 15 的例子，连续两次取商后，每种可能出现的奇支撑大小都会要求一个超过上述上界的秩。

**Lean 证明的范围。** 在 Lean 4.19.0 中，`Walsh64.sharp14 : HasWitness 14 ∧ UpperBound` 构造了一个支撑仿射张满 14 维立方体的带符号 64 点例子，并证明凡支撑张满环境立方体的此类例子，其维数都至多为 14。对嵌在更高维立方体中的支撑，手稿先将支撑中的一点平移到零，再在其仿射包上选取坐标。平移只会使各 Walsh 和乘以一个符号，子空间上的特征标都可以延拓到环境空间。这一步在手稿中证明，秩 6 至 13 的构造则引用 Tarannikov 的定理 2。[Lean 主定理](lean/Walsh64/RoundEight.lean) · [数学证明](PROOF-zh.md)

主定理独立于分类数据。仓库也保留了早期的分类证明，以及 Wills、Jain 和 Singh 提供的补充数据。[数据来源及许可](catalogue/README-zh.md)

## 复现验证

准备好 Lean 4.19.0 后，在仓库根目录运行以下命令。Windows 使用 PowerShell。

~~~powershell
.\Check-Lean.ps1
python -B check.py
~~~

在 Linux 或 macOS 上，从同一目录运行以下命令。

~~~sh
(cd lean && lake build && lake env lean -DwarningAsError=true Audit.lean)
python3 -B check.py
~~~

Lean 审计会打印主定理的类型及其依赖的公理。审计列出的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。PowerShell 脚本还会逐项核对这份名单。可选的 Python 检查只使用标准库，逐一计算秩 14 见证在全部 16,384 个特征标处的 Walsh 值，并检查补充的代表元和固定版本的分类索引。

手稿由 AI 协助完成，现有评阅来自 AI 模型，仍待人类专家评审。本文处理 64 点情形（$`h=3`$），未主张证明的优先权。

原创代码采用 MIT 许可证，手稿和文档采用 CC BY 4.0。分类数据保留上游署名。[许可与署名说明](LICENSE-zh.md)
