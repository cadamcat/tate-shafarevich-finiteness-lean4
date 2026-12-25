[English](README.md) | [简体中文](README_zh.md)

# tate-shafarevich-finiteness-lean4

"每个数域上每条椭圆曲线的 Tate–Shafarevich 群有限"的 Lean 4 证明，陈述与 MathDB 第 [355259](https://mathdb.com/p/355259) 题冻结的形式化陈述完全一致。

- **作者：** Yao Xu（[@cadamcat](https://github.com/cadamcat)）；见[署名说明](AUTHORS.md)。
- **主定理的数学证明与形式化证明：** OpenAI，*Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*（2026 年 12 月 19 日），及其在 [openai/math](https://github.com/openai/math) 中的 Lean 形式化，对以群概形给出的阿贝尔簇证明了该定理（`SAV.main`）。本仓库把这个定理接到 MathDB 关于 Weierstrass 椭圆曲线的陈述上，并把证明移植到 MathDB 检查提交所用的环境 Lean 4.33.1 与 Mathlib v4.33.1。
- 开发过程中使用了 AI 辅助；所有证明都由 Lean 4 内核检查。

## 主要结果

[Submission.lean](Submission.lean) 中的 `Submission.solution : Problem.Target`。`Problem.Target` 定义在 MathDB 冻结的模块 `FtpEvalBench.Sun_TateShafarevich` 中（[mathdb-lean/problems](https://github.com/mathdb-lean/problems)，提交 `a112aa3920fb2ca51721c59b0fb85732c340fe72`，`problems/355259`）。MathDB 检查时自己提供该模块，本仓库不收录，[scripts/verify.sh](scripts/verify.sh) 会下载它。它断言：对任意宇宙中的每个数域 `K` 和 `K` 上每条椭圆的 Weierstrass 曲线 `W`，`W.tateShafarevich` 有限；其中 Tate–Shafarevich 群是从 `W` 的几何点的第一连续 Galois 上同调到 `K` 在所有位处完备化上的上同调的限制映射之核。

最终定理只用到公理 `propext`、`Classical.choice` 和 `Quot.sound`。仓库中没有任何证明使用 `sorry` 或新增公理。

## 桥接

[ShaBridge/](ShaBridge)（889 行）从 OpenAI 关于阿贝尔簇（`SAV.AbVar`）的定理推出 MathDB 的陈述：把任意宇宙中的数域换成 `Type` 中同构的数域；借 OpenAI 库中的射影 Weierstrass 群概形把椭圆曲线变成阿贝尔簇，并给出点群之间与 Galois 作用相容的同构；在每个无限位和有限位上比较局部条件，并通过交叉同态处理不同宇宙中的上同调类；最后把 MathDB 的 Tate–Shafarevich 群单射到 OpenAI 的有限群中。

## 构建与验证

需要 Git、curl 和 [elan](https://github.com/leanprover/elan)，且 `lake` 在 `PATH` 中。在仓库根目录运行：

```sh
lake exe cache get
./scripts/verify.sh
```

脚本下载 MathDB 的模块及其 `Challenge.lean`，核对哈希与 `target_hash` 一致，在 `.verify/` 中连同 formal-conjectures `e04cc601` 构建 `Submission.lean`，并打印公理；出现 `sorryAx` 或其他公理、或对照组不显示 `sorryAx` 时失败。检查记录见 [docs/verification.md](docs/verification.md)。

## 目录与移植

[OAI/](OAI) 收录桥接所导入的 5,608 个 OpenAI 模块（[清单](Verification/oai-files.txt)），其中 2,873 个有改动、新增 1 个。v1.0.0（移植到 Lean 4.33.1）的改动见 [BACKPORT.patch](BACKPORT.patch)，v1.1.0 的改动即标签 `v1.0.0` 与 `v1.1.0` 之间的差异；每个改动过的文件开头都有说明。改动大多是撤回 Lean 4.34 与较新 Mathlib 的改名；少数证明按旧版 API 调整；11 个 `opaque` 常量（MathDB 不接受）改为值为 `Classical.choice …` 的不可展开定义，名称与类型不变。除 5 个内部引理多带一个 `[NumberField K]` 假设外，没有定理陈述被改动。

## 1.1.0 版：去掉元编程

MathDB 拒收导入文件中定义了语法、宏或 elaborator、在编译时运行代码或声明 `partial def` 的提交，因此 OpenAI 发布的证明无法直接在 MathDB 上检查。OpenAI 的库里有许多步骤是用自己写的策略（elaborator 和判定程序）以及辅助语法证明的：v1.0.0 导入的文件中有 138 个含这类元编程（76 个自定义关键字），68 个文件中共有 142 个 `partial def`。1.1.0 版把它们全部去掉：这些自定义策略和语法约 25,000 处的每一处使用（最多的是 `legal` 约 5,700 处、`standardize` 4,100、`trop` 3,200、`cash` 2,400），都换成了它生成的证明，写成标准 Lean 与 Mathlib 策略的脚本或显式证明项；这些策略、语法、它们运行的代码以及 partial 定义都已删除。相对 v1.0.0 改动了 2,463 个文件，只含这类代码的 80 多个模块现在是空的。普通的 `notation` 声明保留（187 个文件中共 346 处），它们只是项的缩写。

陈述的含义不变，形式上有两类变化：原来由自定义策略填写的默认参数（`:= by legal` 等）现在在每处使用时写出；原来由自定义记号计算的值写成了显式项。与 v1.0.0 的构建逐个常量比较，有 48 个常量形式不同（7 个类型、41 个值），Lean 内核逐一确认它们与 v1.0.0 的形式定义相等。v1.0.0 的定理一个都没有少。

显式证明使源码大了很多：约 640 MB（v1.0.0 为 38 MB），最大的文件 8.4 MB。完整构建在 6 个并行进程下约需 50 分钟，单个文件最多需要约 8 GB 内存。

来源及许可证见 [THIRD_PARTY.md](THIRD_PARTY.md)。
