# 猜想 5′：定性平均版本的 Lean 形式化（中文说明）

本仓库包含猜想 5 的一个定性、平均策略版本的 Lean 4 形式化，即猜想 5′：
在有限二人零和博弈中，如果训练对手近似于它自己历史混合策略的等权平均，
并且网络误差、搜索误差、历史对手误差都趋于零，那么双方历史平均策略收敛到
ε-纳什均衡。

本仓库旨在为继续解决原猜想 5 提供协作基础。它**不是**原猜想 5 的证明：原猜想
的速率断言、当前策略收敛、一般和博弈情形、标准 AlphaZero 机制都没有在这里证明，
有些解释下甚至不成立。详见 [ROADMAP.md](ROADMAP.md) 和
[docs/STATEMENT_zh.md](docs/STATEMENT_zh.md)。

## 主要结果

主定理是 [`Conjecture5/Proof.lean`](Conjecture5/Proof.lean) 中的
`DeepSelfPlay.conjecture5`。其陈述和自博弈运行、四个条件的定义在
[`Conjecture5/Definitions.lean`](Conjecture5/Definitions.lean) 中。

已经证明：

- 有限二人零和博弈；
- 结论关于历史等权平均策略 `histP`、`histQ`；
- 证明使用了以下假设：
  - 网络逼近误差趋于零（`CapacityCondition`）；
  - MCTS 搜索误差沿着一个最终超过任意给定界、且至多多项式增长的深度序列趋于零
    （`MCTSCondition`）；
  - 历史对手误差趋于零（`HistoricalOpponentCondition`）；
  - 每轮策略是训练对手的近似最佳响应，误差不超过上述三项之和
    （`SelfPlayRun.update1`、`update2`）。

没有证明：

- 任何收敛速率。`Conjecture5` 使用的是 `ConvergesToEpsNash`，不是
  `PolyExpConvergence`；后者在文件中定义了，但不属于最终定理；
- 当前网络/当前策略的收敛（只证明了历史平均）；
- 一般和博弈；
- “历史对手防止灾难性遗忘”这一机制；
- 有限博弈中“搜索深度最终无上界”的字面解释；
- 标准 AlphaZero 的当前策略自博弈机制。

## 构建

项目使用 Lean 4.37.0、Mathlib 和 Lake。安装
[elan](https://github.com/leanprover/elan) 后：

```sh
lake exe cache get
lake build
```

构建 Comparator 挑战模块（其中故意包含一个 `sorry`）：

```sh
lake build ComparatorChallenges
```

## 独立证明检查

在装有 `bubblewrap` 的 Linux 机器上：

```sh
lake exe cache get
lake comparator --config ComparatorChallenges/Conjecture5.json
```

挑战模块中是带 `sorry` 的定理陈述；解是根库 `Conjecture5`。详见
[ComparatorChallenges/README.md](ComparatorChallenges/README.md)。

## 仓库结构

- [`Conjecture5/Definitions.lean`](Conjecture5/Definitions.lean)：定义与猜想 5 的陈述。
- [`Conjecture5/Proof.lean`](Conjecture5/Proof.lean)：`DeepSelfPlay.conjecture5` 的证明。
- [`Conjecture5.lean`](Conjecture5.lean)：导入证明的根模块。
- [`ComparatorChallenges/`](ComparatorChallenges)：独立定理陈述与 Comparator 配置。
- [`docs/`](docs)：陈述、证明大纲和中文翻译。
- [`ROADMAP.md`](ROADMAP.md)：开放问题与继续解决猜想 5 的路线。
- [`CONTRIBUTING.md`](CONTRIBUTING.md)：构建、风格和贡献约定。

## 状态

这是一个**定性的、平均策略的、零和**版本的猜想 5，是原猜想的弱化替代版本。

在 Lean 4.37.0 下，主库和 Comparator 挑战模块都能成功构建。主定理只依赖标准公理
`propext`、`Classical.choice`、`Quot.sound`。主证明中没有 `sorry`，也没有用户声明的公理。

当前构建会产生一些 linter 警告（未使用变量、已弃用名称、风格建议等），它们不影响正确性；
清理这些警告是路线图中的一项任务。Comparator 挑战用于独立检查。

## 许可证

Apache License 2.0。见 [LICENSE](LICENSE)。

## 致谢

仓库结构参考
[openai/NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler)。
感谢 Lean 4、Mathlib、Lake 和 Comparator 的作者。
