# 银步长 Douglas–Rachford 分裂猜想的反例与末次目标值紧界

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24619664.svg)](https://doi.org/10.5281/zenodo.24619664)
[![Lean 4.14.0](https://img.shields.io/badge/Lean-4.14.0-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Verify CI](https://github.com/XiaTiaoQAQ/silver-drs-counterexample/actions/workflows/verify.yml/badge.svg)](https://github.com/XiaTiaoQAQ/silver-drs-counterexample/actions/workflows/verify.yml)

[English](README.md) | **简体中文**

**作者：** 王逸凡（GitHub：[`@XiaTiaoQAQ`](https://github.com/XiaTiaoQAQ) · 邮箱：`wangyifan@404.fan`）  
**日期：** 2026 年 11 月 28 日  
**Zenodo 永久存档：** [10.5281/zenodo.24619665](https://doi.org/10.5281/zenodo.24619665)（`v1.0.0`） · [10.5281/zenodo.24619664](https://doi.org/10.5281/zenodo.24619664)（所有版本）  
**研究论文：** [独立反例短稿 PDF](paper/counterexample.pdf)（[LaTeX 源码](paper/counterexample.tex)） · [完整工作长稿 PDF](paper/silver-drs.pdf)（[LaTeX 源码](paper/silver-drs.tex)）

---

## 核心结果：严格反驳猜想 5.6

考虑凸复合优化问题 $\min_{x \in \mathbb{R}^d} F(x) = f(x) + g(x)$，其中 $f : \mathbb{R}^d \to \mathbb{R}$ 为梯度 $L$-Lipschitz 连续的凸函数，$g : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ 为闭真凸函数，$x^\star$ 为最优解，$w^\star = x^\star + \gamma \nabla f(x^\star)$ 为 Douglas–Rachford（DR）算子不动点。对第 $i = 1, \dots, N$ 轮（$N = 2^k$），银步长松弛 DRS 迭代为：

$$
x^i = \operatorname{prox}_{\gamma f}(w^i), \qquad
y^i = \operatorname{prox}_{\gamma g}(2x^i - w^i), \qquad
w^{i+1} = w^i + h_i(y^i - x^i),
$$

其中前 $N-1$ 次更新使用银步长松弛序列 $\pi_1 = (\sqrt{2})$、$\pi_{m+1} = (\pi_m, 1+\rho^{m-1}, \pi_m)$（$\rho = 1+\sqrt{2}$），末次计算近端对后输出 $y^N$。

[Abbaszadehpeivasti 与 Zamani（2025）猜想 5.6](https://arxiv.org/html/2509.06676v2#S5.SS1)（`arXiv:2509.06676v2`）基于性能估计（PEP）数值实验猜想：对任意 $\gamma \in (0, (2\sqrt{2}-1)/L)$ 及所有 $N = 2^k$，恒有

$$
F(y^N) - F(x^\star) \le \frac{\|w^1 - w^\star\|^2}{4\gamma\rho^k}.
$$

**本仓库严格反驳了猜想 5.6。** 我们构造了在迭代开始前完全确定的有限维凸函数对 $(f, g)$——其中 $f$ 为有限仿射最大值的 $1/L$-Moreau 包络（处处有限且严格 $L$-光滑凸），$g$ 为有限多面体凸函数，两者均在原点取到全局最小值 $0$（$x^\star = w^\star = 0$，初始半径 $\|w^1 - w^\star\| = 1$）：

| 轮数 $N = 2^k$ | $\gamma L$ | 空间维数 $d$ | 实际末次目标差 $F(y^N)-F(0)$ | 猜想上界 $\frac{1}{4\gamma\rho^k}$ | 越界倍数 | 精确证书 |
| ---: | :---: | ---: | :---: | :---: | :---: | :--- |
| **1024** ($2^{10}$) | $9/5$ | `3999` | $[0.003128802620,\; 0.003128802621]$ | $[0.000037169194,\; 0.000037169195]$ | **`84.177303850–84.177303851×`** | [`counterexample-1024.json`](certificates/counterexample-1024.json) |
| **2048** ($2^{11}$) | $9/5$ | `1539` | $[0.001095937172,\; 0.001095937173]$ | $[0.000015395984,\; 0.000015395985]$ | **`71.183311469–71.183311470×`** | [`counterexample.json`](certificates/counterexample.json) |
| **2048** ($2^{11}$) | $1$ | `7967` | $[0.000860210546,\; 0.000860210547]$ | $[0.000015395984,\; 0.000015395985]$ | **`55.872395614–55.872395615×`** | [`counterexample-unit.json`](certificates/counterexample-unit.json) |

### 更大二幂轮数上的无界发散

同一组有限整数局部数据满足经 Lean 4 内核认证的尾部正性条件（$\eta_9 v_t > U_{it}^+$、$\eta_9 c_i > U_{it}^-$、$\eta_9 > 1$、$U_9 > 3$）。将其复制到 $2^m + 1$ 个正交子空间上，即可对**之后每一个二幂轮数 $N = 4 \cdot 2^m$（$m \ge 9$）** 构造出严格反例，且单位初始半径下的绝对末次目标差按 $N$ 指数级发散到 $+\infty$（$F(y^N) - F(0) > V \cdot 3^{N/1024}$；在 $N=4096$ 处即已高达 $1.51 \times 10^4$，超过猜想上界 $2.3 \times 10^9$ 倍）。

---

## 机理可视化：为何小轮数 PEP 实验没发现失效？

![小轮数精确认证与大轮数指数发散的相变图](figures/counterexample_blowup.png)

![正交移位块构造机理与 512 块精确缩放轨迹](figures/shifted_block_mechanism.png)

---

## 完整正面与反面边界图谱

配套长稿（[`paper/silver-drs.pdf`](paper/silver-drs.pdf)）同时完整刻画了银步长 DRS 上界**何时成立、何时失效**，解释了为何小轮数（$N \le 64$）PEP 数值实验及二次函数测试全部通过，而一般非二次、非保守问题在大轮数下失稳：

![银步长 DRS 完整结论边界图](figures/landscape_summary.png)

* **小轮数一般函数类仍严格成立（定理 1(c)）：** 精确 $\mathbb{Q}(\sqrt{2})$ / 整数合同 PSD 证书证明，一般有限维函数类在 $N \in \{2, 4, 8, 16, 32, 64\}$ 上于整个猜想区间内满足精确紧界（以及 $N=128, \gamma L \le 17/16$ 与 $N=256, \gamma L \le 1/16$）。
* **全二幂轮数成立的子类：** 任意凸二次 $f$ + 任意闭真凸 $g$（定理 4，覆盖 $(0, 2\sqrt{2}-1]$ 并确定最优阶 $\Theta(N^{-\log_2\rho})$）；残差映射为保守梯度场的非线性函数对（定理 5）；一维与可分离情形（定理 1(a)）；强凸 $\gamma\mu \ge 1/3$（定理 1(f)，纯 Lean 4 [`Contractive.lean`](Contractive.lean)）；单次查询精确阈值 $\gamma L \le 2\sqrt{2}-1$（[`OneQuery.lean`](OneQuery.lean)）。
* **任意预定实松弛序列的最坏速率下界（命题 3）：** 即使每轮重新优化松弛参数，一般类最坏阶仍至少为 $\Omega(N^{-\log_2(1+\sqrt{2})})$（[`Polyhedral.lean`](Polyhedral.lean)）。

---

## 独立复现与验证命令

### 1. 反例精确复核（仅需 Python 3.10+ 标准库，零外部依赖）

```bash
# Q(sqrt(2)) 精确域算术复核（主反例 71.18 倍）
python3 -B shifted_blocks.py certificates/counterexample.json

# 独立 224 位向外取整区间算术全空间展开复核（共核对 10,757,122 个有序支撑对）
python3 -B replay_counterexample.py certificates/counterexample.json

# 其余两份证书：N=1024（84.18 倍）与标准步长 gamma*L=1（55.87 倍）
python3 -B shifted_blocks.py certificates/counterexample-1024.json
python3 -B replay_counterexample.py certificates/counterexample-1024.json
python3 -B shifted_blocks.py certificates/counterexample-unit.json
python3 -B replay_counterexample.py certificates/counterexample-unit.json
```

### 2. Lean 4.14.0 内核验证（0 `sorry`、0 自定义公理、0 `native_decide`）

```bash
lake exe cache get
lake build
lake env lean EndToEndCounterexample.lean
```

默认构建中的 `SilverDR.Counterexample.conjecture_5_6_counterexample` 是无前提定理。它从整数表构造标准 1539 维欧氏空间上的两个函数，证明全局凸性、梯度余强制性、两次近端映射与原点不动点，并验证全部 2048 次查询和 2047 次更新。末次目标差严格超过猜想上界的 71 倍。[端到端定理](EndToEndCounterexample.lean)

同一模块还证明所有 $m \ge 9$ 的二幂反例，以及该族单位半径实例的绝对末次目标差趋于正无穷。上述四个顶层定理的公理输出均为 `[propext, Classical.choice, Quot.sound]`。[核验记录](verification.txt)

### 3. 致谢

本研究使用了 AI 工具辅助探索与验证。
