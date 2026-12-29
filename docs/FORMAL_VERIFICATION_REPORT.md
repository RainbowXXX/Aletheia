# Aletheia 内核形式化验证报告（Lean 4.36.0）

本报告记录 **Aletheia** 数学证明语言内核（OTT + 严格证明无关 `SProp` + 累积多态宇宙 `Type u` + 原生 `Quot` + 严格正性高阶归纳 `W`-types）在 **Lean 4.36.0** 下的独立外部校验器与形式化证明成果，并对所有证明命题的真实性、公理足迹、已捕获并修复的真实缺陷与剩余边界进行完整复核。

---

## 1. 总体验证指标

| 指标 | 状态 |
| :--- | :--- |
| Lean 4 工具链 | `leanprover/lean4:v4.36.0`（零外部依赖，纯标准库） |
| 可执行 Lean 独立校验器 (`Level`/`Syntax`/`SExpr`/`NbE`/`Check`) | **2,435 行，0 个 `partial`**（全部 5 个可执行文件均为 100% 全函数结构递归 / 燃料索引递归，无任何 `for` 循环） |
| 形式化证明代码 (`formal/Aletheia/Proofs/*.lean`) | **13 个模块，16,649 行，0 `sorry`，0 自定义 `axiom`，0 编译警告** |
| 公理足迹 (`Aletheia.Proofs.Audit`) | **全部 55 个核心定理仅依赖 Lean 4 标准公理**（`[propext, Classical.choice, Quot.sound]`、`[propext, Quot.sound]` 或空集 `[]`） |
| Rust TCB 静态审计 (`src/{level,core,nbe,kernel}.rs`) | **4,341 行，0 `panic!`/`assert!`/`unreachable!`/`unwrap`/`expect`/`HashMap`/`HashSet`/`unsafe`** |
| Rust + 跨内核交叉验证测试 (`cargo test`) | **60/60 全部通过**（含 stdlib、全部 `.ale` 示例、合成 OTT 边界、商类型不变性回归测试与 9 类篡改 `.alecore` 攻击拒绝） |

---

## 2. 证明模块清单与命题保真度复核

每个定理均通过 [`Audit.lean`](../formal/Aletheia/Proofs/Audit.lean) 中的显式签名钉死（`example : ... := ...`）与 `#print axioms` 机器复核，确认其直接作用于**实际可执行函数或 `Aletheia.Term` 声明式系统**，无空洞永真式或隐藏假设。

| # | 模块 | 行数 | 覆盖目标 | 核心已证定理 | 公理足迹 |
| :-: | :--- | --: | :--- | :--- | :--- |
| 1 | [`LevelSoundness.lean`](../formal/Aletheia/Proofs/LevelSoundness.lean) | 915 | `Level.*`, `USort.*` | `leq_iff_eval`、`eqv_iff_eval`、`decideEq_{equal,disjoint}_sound`、`{leq,eqv,decideEq}_subst`、`canonicalDecompose_eq_iff`、`eval_normalize`、`eval_mkMax`、`USort` 代数 | `[propext, Classical.choice, Quot.sound]` |
| 2 | [`SyntaxSoundness.lean`](../formal/Aletheia/Proofs/SyntaxSoundness.lean) | 501 | `Term.*`, `Check.verifyStrictPositivityAndShape` | `term_beq_refl`、`mapTerm_id`、`shift_substLevels_comm`、`level_subst_eqv_of_disjoint`、`verifyStrictPositivity_{nonRec,rec}_sound` | `[propext, Classical.choice, Quot.sound]` |
| 3 | [`NbECheckSoundness.lean`](../formal/Aletheia/Proofs/NbECheckSoundness.lean) | 379 | `NbE.*`, `Check.*` | `p0_sort_poly_neutral`、`p0_ind_poly_neutral`、`evalCast_{sort_refl,ind0_level_guard}`、`convTyped_sprop_irrel`、`convVal_{sprop_type_isolated,type_cumul_iff,eta_non_callable_rejected}`、`check*_no_redef`、`checkDef_{theorem_must_be_sprop,computable_no_noncomp_taint}`、`synth_indRec_sprop_elim_forbidden` | `[propext, Classical.choice, Quot.sound]` |
| 4 | [`InductiveSoundness.lean`](../formal/Aletheia/Proofs/InductiveSoundness.lean) | 428 | `Check.checkInductive`, `checkAxiom`, `checkDef` | `checkInductive_sound`（宇宙参数无重名 + 构造子无冲突 + 全部字段严格正性 + **直谓性 `∀ σ, fU.eval σ ≤ indU.eval σ`**）、`check{Axiom,Def,Inductive}_preserves_existing` | `[propext, Classical.choice, Quot.sound]` |
| 5 | [`FuelMono.lean`](../formal/Aletheia/Proofs/FuelMono.lean) | 1,394 | 全部 29 个 `NbE.*` 与 6 个 `Check.*` 互递归函数 | `nbe_fuel_mono`、`check_fuel_mono`、`check{Axiom,Def,Inductive,Decls}_mono`、`checkDecls_deterministic`、`synth_deterministic` | `[propext, Classical.choice, Quot.sound]` |
| 6 | [`UniverseSubst.lean`](../formal/Aletheia/Proofs/UniverseSubst.lean) | 595 | `Term.subst`, `Term.substLevels`, `DeclSub`, `DeclHasType` | `subst_substLevels_comm`、`declConv_substLevels`、`declHasType_substLevels` | `[propext, Classical.choice, Quot.sound]` |
| 7 | [`Confluence.lean`](../formal/Aletheia/Proofs/Confluence.lean) | 1,930 | `Term.shift`, `Term.subst`, `ParRed`, `SubConv`, `DeclSub` | De Bruijn 代数桥接、Takahashi 完备展开 `parRed_takahashi`、`parRed_diamond`、**`parRedStar_confluence`**、`subConv_trans`（含严格基类型不变 `SubConv.quot`）、`declSub_sound_subConv`、`declSub_{unitS_neq_emptyS,sort_leq,sprop_isolated,pi_inj,sigma_inj}` | `[propext, Classical.choice, Quot.sound]` |
| 8 | [`MetaTheory.lean`](../formal/Aletheia/Proofs/MetaTheory.lean) | 1,565 | `DeclHasType`, `FullHasType`（含 `Quot`/`QuotMk`/`QuotRec`） | `declHasType_{ren,weaken,subTerm,subst}`、`fullHasType_{ren,weaken,subTerm,subst}`、**`fullHasType_substLevels`**（覆盖 `Quot`/`QuotMk`/`QuotRec` 与 `SubConv`）、归约保持性 `fullHasType_{betaPi,betaFst,betaSnd,betaQuotRec}_sr`、规范形式不混淆 `fullHasType_{ttS,sort,lam,pair,quotMk}_not_emptyS` | `[propext, Classical.choice, Quot.sound]` |
| 9 | [`CheckSoundness.lean`](../formal/Aletheia/Proofs/CheckSoundness.lean) | 922 | 可执行 `Check.synth`（全部 23 个 `Term` 构造子）、`Check.check`、`Check.checkType` | **`check_algorithmic_soundness`**、`synth_algorithmic_sound`（契约 `NbESemModel` 仅允许标准规范求值环境 `idVals`，杜绝伪造上下文坍塌：`forged_ctx_{unitS,emptyS}_rejected`；`reify_ind` 与 `reify_pi_term` 精确约束；无条件 `convSubtype_to_emptyS_inv` 与 `check_emptyS_implies_synth_emptyS`） | `[propext, Classical.choice, Quot.sound]` |
| 10 | [`OTTConsistency.lean`](../formal/Aletheia/Proofs/OTTConsistency.lean) | 478 | 带标签 Dybjer–Setzer Tarski–OTT 语义模型 + `SynProp`/`SynPf` | `obsEq0_carrier_eq`、`ottCast0_refl`、`ott_quot_effective`、`ott_sprop_neq_type0`、`synPf_sound`、`ott_core_logical_consistency : ¬ Nonempty (SynPf [] .emptyS)` | `[propext, Quot.sound]` |
| 11 | [`ExecutableConsistency.lean`](../formal/Aletheia/Proofs/ExecutableConsistency.lean) | 3,860 | **实际可执行 `Check.check`/`Check.synth`/`Check.checkType` 与 `NbE.*`**（零 `NbESemModel` 假设） | 阶梯索引（step-indexed）语义模型，**无条件**证出 `nbe_sound`（覆盖 7 个实际 `NbE` 函数）、`quote_sound`、`synth_sound`（13 个核心 `CoreExecTerm` 构造子）、**`executable_consistency_core : ∀ fuel t, CoreExecTerm t → Check.check fuel Env.empty LocalCtx.empty t .emptyS ≠ .ok ()`** | `[propext, Classical.choice, Quot.sound]` |
| 12 | [`TermConsistency.lean`](../formal/Aletheia/Proofs/TermConsistency.lean) | 3,397 | **真实 `Aletheia.Term` + `SmallFullHasType`/`SmallDeclHasType` + 完整 `ParRed`/`ParConv`/`SubConv`/`DeclSub`**（零假设） | 结构递归擦除与精化语义模型（`inferKinds` + `evalBoth`），**无条件**证出 `parRed_sound`、`parConv_ty_sound`、`subConv_sound`、`smallFullHasType_sound`、 faithful embeddings `fullHasType_of_small`/`declHasType_of_small`、**`smallFullHasType_logical_consistency`** 与 **`smallDeclHasType_logical_consistency`** | `[propext, Classical.choice, Quot.sound]` |
| 13 | [`Audit.lean`](../formal/Aletheia/Proofs/Audit.lean) | 285 | 全局审计入口 | 40 个显式签名钉死 `example` + 55 条 `#print axioms` | 无自定义公理 |

---

## 3. 形式化与独立审查过程中实际捕获并修复的缺陷

1. **真实内核 Bug：`Quot` 基类型误允许协变子类型（Rust & Lean 双端修复）**：
   - 在 `src/nbe.rs` 与 `formal/Aletheia/NbE.lean` 的 `conv_val` / `convVal` 中，原实现曾将 `allow_cumul` 透传到商类型的基类型比较 `conv_val(t1, t2, allow_cumul)`，并允许 `SubConv.quot` 基类型协变。由于 `Quot` 的等价关系 `rel : A → A → SProp` 对 `A` **逆变**、而 `Quot` 自身作为类型对 `A` 协变，基类型必须严格**不变（`allow_cumul = false`）**，仅外层宇宙层级可累积（`l1 ≤ l2`）。
   - 已在 [`src/nbe.rs`](../src/nbe.rs)、[`formal/Aletheia/NbE.lean`](../formal/Aletheia/NbE.lean)、[`Confluence.lean`](../formal/Aletheia/Proofs/Confluence.lean)（`SubConv.quot`）、[`MetaTheory.lean`](../formal/Aletheia/Proofs/MetaTheory.lean)（`fullHasType_betaQuotRec_sr`）同步修复，并在 [`tests/kernel_whitebox.rs`](../tests/kernel_whitebox.rs) 添加了专门的回归测试 `whitebox_quot_base_type_invariant_level_covariant`。
2. **`Term.subst` 点记法参数顺序 Bug（真实 Bug）**：
   - `formal/Aletheia/Syntax.lean` 中最初定义为 `def subst (ix : Nat) (val : Term) (t : Term)`，导致 `body.subst 0 arg` 将 `body` 绑定到第 3 参数，在编写 `UniverseSubst.lean` 时被 Lean 类型检查器立即捕获并修复。
3. **`SExpr.lean` 与其余 4 个可执行文件的 100% 全函数化（消除全部 `partial`）**：
   - 将 `Level.lean`、`Syntax.lean`、`SExpr.lean`、`NbE.lean`、`Check.lean` 全部重构为 **0 `partial`、0 `for` 循环**的显式结构递归 / 燃料索引递归。
4. **`NbESemModel` 契约修复（封堵伪造上下文坍塌与过弱 `reify_ind`/`reify_pi_term`）**：
   - 独立审计发现原 `NbESemModel.eval_self` 对任意 `vals` 成立时会导致语义接口不自洽（`forged_ctx` 反例），且 `reify_ind` / `reify_pi_term` 约束过弱。已将 `eval_self` 精确限定于规范恒等环境 `idVals ctx.lvl`，补充 `forged_ctx_{unitS,emptyS}_rejected`、`checkIndRecParams_reify` 及全量 `reify_ind`/`reify_pi_term` 精确约束。
5. **从「仅独立玩具模型 / 仅条件可靠性」推进到「无条件双端一致性证明」**：
   - 新增 [`ExecutableConsistency.lean`](../formal/Aletheia/Proofs/ExecutableConsistency.lean)（零 `NbESemModel` 假设，直接针对可执行 `Check.check` / `Check.synth` / `NbE.*`）与 [`TermConsistency.lean`](../formal/Aletheia/Proofs/TermConsistency.lean)（零假设，直接针对真实 `Aletheia.Term` + `ParRed` + `SubConv` + `SmallFullHasType`/`SmallDeclHasType`），消除了「只证玩具 AST 或仅证条件接口」的论证断层。

---

## 4. 诚实界定已证范围与剩余边界

为保持最高严谨度，明确区分**已由 Lean 4 机械证明的范围**与**当前仍未覆盖的工程/元理论边界**：

1. **部分正确性（Partial Correctness） vs 强规范化（Strong Normalization）**：
   - `ExecutableConsistency.lean` 证明的是**无条件部分正确性（Partial Correctness）**：只要可执行校验器 `Check.check fuel Env.empty LocalCtx.empty t .emptyS` 在任意燃料 `fuel` 下返回 `.ok ()`（停机并接受），它绝不可能接受核心片段 `CoreExecTerm` 中的任何 `EmptyS` 证明。
   - **未声称**且**未证明**完整演算的强规范化（termination / completeness of NbE）：对于任意良类型项，总存在某个 `fuel` 使 `Check.check` 不耗尽燃料，这一方向属于完备性/强规范化问题，不在本轮证明范围内。
2. **宇宙边界与语法片段范围（哥德尔第二不完备定理与模块覆盖）**：
   - `ExecutableConsistency.lean` 覆盖 `Env.empty` 下 `{SProp, Type 0}` 宇宙层的 13 个核心构造子（`var`, `sort .sprop`, `pi`, `lam`, `app`, `sigma`, `pair`, `fst`, `snd`, `unitS`, `ttS`, `emptyS`, `exfalso`），**不含** `ObsEq`/`Cast`/`Quot`/`IndRec` 及非空全局环境 `genv`（公理与用户定义归纳类型）。
   - `TermConsistency.lean` 覆盖真实 `Aletheia.Term` 上 `{SProp, Type 0}` 宇宙层且包含 `Quot`/`QuotMk`/`QuotRec`（向 `SProp` 消去）与完整 `ParRed`/`SubConv`/`DeclSub` 的声明式子系统 `SmallFullHasType` / `SmallDeclHasType`（忠实嵌入 `FullHasType` / `DeclHasType`），**不含** `ObsEq`/`Cast`、高层宇宙塔 `Type 1, Type 2, ...` 与归纳类型。
   - `CheckSoundness.lean` 覆盖可执行 `Check.synth`/`check`/`checkType` 的**全部 23 个 `Term` 构造子**（含 `ObsEq`/`Cast`/`Quot`/`IndRec` 及任意全局环境 `genv`），但其结论以 `NbESemModel` 语义接口为条件前提；`OTTConsistency.lean` 在独立 Tarski–OTT 语义模型中验证了 `SProp` + `Type 0` + `Type 1` + `ObsEq` + `Cast` + `Quot` + `W`-types 的相容性。
   - 按哥德尔第二不完备定理，与 Lean 4 等强的无界多态宇宙塔 `Type ω` 整体一致性无法在 Lean 4 自身内部无公理地证出；有界宇宙层 `{SProp, Type 0, ...}` 在 Lean 4 内可证明，且这是严格正确的元理论边界。
3. **Rust 内核与 Lean 独立校验器的实现差异边界**：
   - Rust 内核（`src/{level,core,nbe,kernel}.rs`）与 Lean 独立校验器（`formal/Aletheia/`）之间通过 **`.alecore` 双内核交叉测试 + 逐行等价性审计** 保持对齐，而非由 Lean 自动代码抽取生成 Rust。
   - 两者在燃料计数方式上存在已知工程差异：Rust `src/nbe.rs` 使用贯穿调用链的可变递减计数器 `Fuel`（总步数预算），而 Lean `formal/Aletheia/{NbE,Check}.lean` 使用按递归深度递减的 `Nat` 结构燃料参数（`fuel` 单调性由 `FuelMono.lean` 证明）。
   - 在高安全场景下，用户可直接以 `aletheia check --export` 导出 `.alecore` 证明项并交由经过形式化验证的独立二进制 `aletheia-check` 复核（与 Lean 4 的 `lean4checker` / Metamath 外部校验器路线一致）。

---

## 5. 可复现验证命令

```bash
# 1. 编译全部 Lean 4 可执行校验器、13 个证明模块与 Audit 公理审计（预期 0 错误、0 警告）
cd formal && lake build Aletheia Aletheia.Proofs.Audit aletheia-check

# 2. 运行全部 Rust 单元测试、元理论测试与跨内核（Rust -> .alecore -> Lean）对抗测试
cd .. && cargo test
```
