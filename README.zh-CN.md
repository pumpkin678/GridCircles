# 两排格点确定的圆数 | OEIS A384700

[English](README.md) · 简体中文

[原题](https://oeis.org/A384700) 由 Scott R. Shannon 和 N. J. A. Sloane 收录。这里形式化原题的两排等距、上下对齐的格点，列编号取 0 到 n−1。任意点列的极值推广不在本工程的证明范围内。

## 复查

本证明在 OpenAI Codex 的协助下完成。主定理是 [`GridCircles.a384700_geometric`](A384700.lean#L468)。

需要 Git 和装有 Lake 的 Lean 4 环境。使用 elan 时，工程内的 lean-toolchain 会指定 Lean 4.19.0。Mathlib 固定到 v4.19.0。初次运行需要联网获取依赖。

在 GridCircles 目录中运行以下命令。

```sh
lake exe cache get
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true A384700.lean
```

第二条命令直接检查源文件。预期的五行公理检查结果保存在 axioms.txt。若已在相同版本的 Mathlib 工程中，只需复制 A384700.lean 并执行第二条命令。

若想从另一个文件导入证明，继续运行以下命令。

```sh
lake build A384700
lake env lean Audit.lean
```

Audit.lean 检查定理类型，并由通式推导 n = 1、2、5、50 时的数值。它不参与主证明。

## 读证明

所有声明位于 GridCircles 命名空间。

| 声明 | 数学含义 |
|---|---|
| Circle、On | 用实数圆心和半径平方表示圆，直接写出格点所在的圆方程 |
| Triple、Determined | 一排取两个不同点，另一排取一个点，覆盖所有不共线三点组 |
| unique_circle | 每个这样的三点组都恰好确定一个圆 |
| throughThree、throughThree_eq | 直接数覆盖至少三个格点且半径平方为正的圆，证明该定义与三点组定义等价 |
| key_eq | 同一行两点给出相同的截距参数，当且仅当横坐标相同或两者之和等于 s |
| card_singles、card_doubles | 固定圆心横坐标 s/2，至少命中一点的截距参数有 n−r 个，命中两点的有 r 个 |
| card_sections | 对上下两排取并集并扣掉交集，得到该轴上的圆数 2nr−3r² |
| circles_eq、decode_injective | 有限编码既覆盖所有合格的圆，又无重复 |
| first_moment、second_moment | 通过反射对称和归纳计算 r 与 r² 的总和 |
| a384700_geometric | 圆集有限，并满足 4a(n) + n² + 4n = 2n³ + 3(n mod 2) |
| a384700_even、a384700_odd | 原题对应的两个实数闭式 |

主定理对所有自然数 n 成立，包括空网格。分母已清掉，整数等式没有自然数截断减法。奇偶推论使用实数除法。

## 检查范围

本次使用同版本的本地 Mathlib 缓存检查源码，也从独立模块导入了编译结果。完整证明的公理检查仅列出 propext、Classical.choice 和 Quot.sound。形式化可以核验给定命题的推导，无法确定证明的首创性。
