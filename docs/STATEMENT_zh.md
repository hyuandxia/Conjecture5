# 猜想 5 与 Lean 版本猜想 5′（中文翻译）

## 原始猜想

> **猜想 5（深度自博弈的收敛条件）。** 若满足以下条件，AlphaZero 式自博弈会收敛到 ϵ-纳什均衡：
>
> 1. 博弈具有唯一的纳什均衡（从而排除循环）。
> 2. 网络具有足够的容量（通用逼近）。
> 3. MCTS 提供多项式深度的前瞻。
> 4. 历史对手防止灾难性遗忘。
>
> 收敛速率对博弈复杂度呈多项式依赖，对 1/ϵ 呈指数依赖。

## Lean 版本猜想 5′

> **猜想 5′（Lean 版本）。** 在有限二人零和博弈中，若满足以下条件，深度自博弈会收敛到 ε-纳什均衡：
>
> 1. 博弈具有唯一的纳什均衡。
> 2. 网络具有足够的容量（通用逼近），并且网络逼近误差最终趋于零。
> 3. MCTS 的搜索深度最终没有上界，至多随轮数呈多项式增长，并且搜索误差随搜索深度增加而趋于零。
> 4. 训练对手的混合策略，与它从开始到当前轮次所用混合策略的等权平均足够接近，并且该逼近误差最终趋于零。
> 5. 每轮选择的混合策略是针对训练对手的近似最佳响应，其逼近误差不超过网络逼近误差、搜索误差与历史对手误差三者之和。
>
> 那么，对任意 ε > 0，存在一个轮次 T，使得从第 T 轮起，由每个玩家从开始到当前轮次所用混合策略的等权平均所组成的策略对满足：任一玩家单方面切换到任何其他混合策略，在平均收益上至多增加 ε。这里不对收敛速率作任何断言。

## 本仓库的 Lean 形式化

本仓库在 [`Conjecture5/Definitions.lean`](../Conjecture5/Definitions.lean) 中形式化了上述条件，并在
[`Conjecture5/Proof.lean`](../Conjecture5/Proof.lean) 中证明了：

```lean
theorem conjecture5 {A B : Type*} [Fintype A] [Fintype B]
    (u : A → B → ℝ) (r : SelfPlayRun u) : Conjecture5 u r
```

其中 `Conjecture5` 的定义是：

```lean
def Conjecture5 (u : A → B → ℝ) (r : SelfPlayRun u) : Prop :=
  Condition1 u → CapacityCondition u r → MCTSCondition r →
    HistoricalOpponentCondition u r → ConvergesToEpsNash u r
```

注意：

- 这里的结论是 `ConvergesToEpsNash`（定性、历史平均策略），**不包含速率断言**。
  文件中定义了 `PolyExpConvergence`，但它不属于最终定理 `Conjecture5`。
- `SelfPlayRun` 把网络误差、搜索误差、历史对手误差作为三个抽象误差序列；
  定理是条件性的：它不构造具体的 AlphaZero 运行，也不验证某个具体算法满足这些误差条件。
- 证明没有使用 `Condition1`（唯一纳什均衡），也没有使用 `HasUniversalApproximation`
  和深度的多项式增长上界。详见 [`docs/PROOF.md`](PROOF.md)。
- 在有限博弈中，MCTS 深度实际上受博弈树深度限制；`depth : ℕ → ℕ` 在这里是抽象建模，
  不是严格意义下的有限博弈树深度。这一点列在 [`ROADMAP.md`](../ROADMAP.md) 的开放问题中。

## 本仓库证明了什么、没有证明什么

**证明了：**

- 有限二人零和博弈；
- 历史平均策略的定性收敛：对任意 `ε > 0`，最终 `(histP r t, histQ r t)` 是 `ε`-纳什；
- 误差可以分解为网络、搜索、历史对手三部分，只要它们的总和趋于零。

**没有证明：**

- 原猜想 5 的收敛速率；
- 当前网络/当前策略的收敛（只证明了历史平均）；
- 一般和博弈；
- 原版 AlphaZero 的当前策略自博弈机制；
- “历史对手防止灾难性遗忘”这一机制（形式化的是历史平均假设）；
- 有限博弈中“搜索深度最终无上界”的字面解释。

更详细的对照表见 [`docs/STATEMENT.md`](STATEMENT.md)，后续研究路线见
[`ROADMAP.md`](../ROADMAP.md)。
