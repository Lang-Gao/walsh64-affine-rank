# Lean 形式化验证

中文 · [English](README.md)

第八轮总入口是 `Walsh64.sharp14 : HasWitness 14 ∧ UpperBound`。工程固定 Lean 4.19.0，使用 Lean 标准库。`HasWitness n` 要求 64 点带符号平坦谱的支撑仿射张满 $`n`$ 维立方体。主定理给出 $`n=14`$ 的例子，并证明所有满足这个谓词的 $`n`$ 都至多为 14。定理依赖的几何引理和计数均在工程内证明。任意嵌入支撑到其仿射包的坐标约化见纸面证明，秩 6 至 13 的构造见 Tarannikov 定理 2。[数学证明与文献](../PROOF-zh.md)

| 定理或模块 | 验证对象 |
|---|---|
| `Walsh64.has_witness_14` | 64 个互异的带符号频率张满 14 维，所有 Walsh 值为 ±8 |
| `WeightTwentyEight.cubic_rank` | 任意 28 点三次矩全偶集的仿射秩至多 7 |
| `OddRankCounting.small_direction_incidence` | 仿射独立基点与其余点的关联数强迫出现小重数方向所需的双计数不等式 |
| `OddRankLift.fold_smaller` | 若非零方向有 2、4、6 对奇点，取商的奇点数和最大秩损失 |
| `Walsh64.flat_odd_rank` | 真实平坦整数行的奇支撑在五个指定重量上的仿射秩上界 |
| `Walsh64.multiplicity_cap15` | 满秩 15 维候选在任意非零方向至多有六对点 |
| `Walsh64.full_of_weight48` | 第二次取商的 48 个奇点必须张满 13 维 |
| `Walsh64.sharp14` | 最大仿射秩恰好为 14 |

`hRank` 是把每个频率点加上常数坐标 1 后得到的线性秩。对非空支撑，它等于仿射秩加一。纸面 48 点上界为 12，在 Lean 中相应的齐次秩上界是 13。

在 Windows 上，从仓库根目录运行以下命令。

~~~powershell
.\Check-Lean.ps1
~~~

单独检出仓库时，脚本可使用 PATH 中的 Lean 4.19.0。在 Linux 或 macOS 上，进入仓库的 `lean/` 目录后运行以下命令。

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

`Audit.lean` 输出总定理类型与所用公理。PowerShell 检查器接受 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。工程还保留早期依赖外部分类的入口，供核对历史证明。第八轮的总定理独立于该分类。[总入口](Walsh64/RoundEight.lean) · [主证明](../PROOF-zh.md) · [第七轮历史依赖](../ROUND7-zh.md)
