-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Fork

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

variable {f : p.V ⟶ₕ p.V}

abbrev pair := Little.prod cell cell
abbrev left := Little.fst cell cell
abbrev right := Little.snd cell cell

/-- Pointer reading identity on left and `f` on right. -/
def plot (f : p.V ⟶ₕ p.V) := fork (eye p) ((eye p).comp f)

theorem legal_plot : Legal (plot (p:=p)) := by unfold plot; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_fork J) (legal_auto (eye p) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J)
  (legal_auto p.V J)) (legal_auto p.V J)) (legal_auto (pow p.V cell.ix) J)) (legal_auto (eye p) J)) ‹Plot x›)

theorem carries (h : Mobile f) : Passable (plot f) :=
  fork_passable sight (sight.comp h)

/-- Compiled graph: trace of the plot. -/
def graph (f : p.V ⟶ₕ p.V) (h : Mobile f) :=
  w.trace pair _ (carries h)

theorem legal_graph : Legal w.graph := by unfold graph; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_trace w pair J_1) (Plot.app (legal_plot J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1)
                                            (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun i => carries (x_1 i))

variable (h : Mobile f)

private theorem mono (a : Little.Arr pair cell)
    (k : w.graph f h ⊓ (w.act a).ker = ⊥) :
    ((w.act a).comp (w.graph f h).inc).Injective := by
  rw [Hom.injective_iff]
  intro x hx
  apply (w.graph f h).inc_injective
  rw [Hom.apply_zero, ← Sub.mem_bot, ← k]
  rw [Hom.comp_apply] at hx
  exact Sub.mem_inf.mpr ⟨Sub.inc_mem _ _,Hom.mem_ker.mpr hx⟩

/-- Left projection bijective by `faithful` and `onto_cell`. -/
theorem chart : ((w.act left).comp (w.graph f h).inc).Bijective := by
  have e : (run p left).comp (plot f) = eye p := fork_fst ..
  constructor
  · refine w.mono h left (w.faithful (carries h) left (Moves.id p.base)
      (by rw [e,Hom.comp_id]) ?_)
    have k : (Hom.id p.V).Injective := Hom.injective_iff.mpr (by simp)
    change activateScale.Tiny (Hom.id p.V).ker.dim.val
    rw [k.ker, Sub.dim_bot]
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Tropic.Step.zero q4
     have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 8) q5) (@Iff.refl _) q7
     have q9 := Tropic.Step.cmp_link q4 (Scale.v activateScale) (Ej 8) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     have q10 := Tropic.Op.subRow q4 (Scale.v activateScale) (Scale.v activateScale)
     have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.v activateScale) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q4))))
     have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ q10 (Tropic.X.NF.atom q4 (Scale.v activateScale)) (Tropic.X.NF.atom q4 (Scale.v activateScale)) q11
     have q13 := Tropic.Op.eqSub q4 (Scale.v activateScale) (Scale.v activateScale)
     have q14 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v activateScale) (Scale.v activateScale))) q13 rfl
     have q15 := Tropic.X.D.good _ _ q6 _ _ _ q12 (Tropic.Step.of_zero _ _ false q14)
     have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q16
     have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
     have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
     have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q17 q18) q19
     have q21 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q20 rfl q19
     have q22 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 rfl) q21
     have q23 := fun (q2 : Tropic.Cmp q4 (Scale.v activateScale) q5 q6) => Tropic.Step.cmp_link _ _ _ _ q2 q9 q22
     have q24 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v activateScale) 1 (@Scale.R.val z.G 0)))
     have q25 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v activateScale) q5 q6) q24 q23
     have q26 := fun (q1 : @Not (@Scale.Tiny activateScale (@Scale.R.val z.G 0))) => q1 q25
     exact Classical.byContradiction q26)
  · rw [← Hom.range_eq_top_iff, Hom.range, Hom.image_comp]
    change (w.act left).image (w.graph f h).inc.range = ⊤
    rw [Sub.inc_range]
    exact w.onto_cell (carries h) left e

/-- Compiled operator: invert the left projection from compiled graph,
 then project right. -/
def compile (f : p.V ⟶ₕ p.V) (h : Mobile f) : w.stone ⟶ₕ w.stone :=
  ((w.act right).comp (w.graph f h).inc).comp (Hom.inv _ (w.chart h))

theorem legal_compile : Legal w.compile := by unfold compile; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (legal_auto (stone w) J_1)) (Plot.app
                                                (Plot.app (Sub.legal_obj J_1) (legal_auto (room w pair) J_1)) (Plot.app (Plot.app (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                                                (plot_proof fun i => x_1 i)))) (legal_auto (room w cell) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (Plot.app (Plot.app (Sub.legal_obj J_1) (legal_auto
                                                (room w pair) J_1)) (Plot.app (Plot.app (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => x_1 i))))
                                                (legal_auto (room w (Little.prod cell cell)) J_1)) (legal_auto (room w cell) J_1)) (legal_auto (act w right) J_1)) (Plot.app (Plot.app (Sub.legal_inc J_1) (legal_auto (room w pair) J_1))
                                                (Plot.app (Plot.app (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => x_1 i))))) (Plot.app (Plot.app (Plot.app
  (Plot.app (Hom.legal_inv J_1) (Plot.app (Plot.app (Sub.legal_obj J_1) (legal_auto (room w pair) J_1)) (Plot.app (Plot.app (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  (plot_proof fun i => x_1 i)))) (legal_auto (stone w) J_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_1) (Plot.app (Plot.app (Sub.legal_obj J_1) (legal_auto (room w pair) J_1)) (Plot.app (Plot.app
  (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof fun i => x_1 i)))) (legal_auto (room w (Little.prod cell cell)) J_1)) (legal_auto (room w cell) J_1)) (legal_auto
  (act w left) J_1)) (Plot.app (Plot.app (Sub.legal_inc J_1) (legal_auto (room w pair) J_1)) (Plot.app (Plot.app (legal_graph w J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_proof
  fun i => x_1 i))))) (plot_proof fun i => chart w (x_1 i)))

/-- Tiny kernel of `f` gives injectivity of right projection by `faithful`. -/
theorem compile_inj (t : activateScale.Tiny f.ker.dim.val) : (w.compile f h).Injective :=
  (w.mono h right (w.faithful (carries h) right h (fork_snd ..) t)).comp
    (Hom.inv_bijective _).1

theorem at_graph {y : (w.room pair).El ⊤} (hy : y ∈ₕ w.graph f h) :
    w.compile f h (w.act left y) = w.act right y := by
  rw [← (w.graph f h).inc_range] at hy
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  rw [compile, ← Hom.comp_apply (w.act left), Hom.comp_apply, Hom.inv_apply,Hom.comp_apply]

/-- Read an application of compiled `f` on any trace.
  If raw matrices read `g` and `f.comp g` on the pointer, use `project` for the
  pair of matrices to land in compiled graph. -/
theorem compute {F : Pointer p A} (k : Passable F)
    {y : (w.room A).El ⊤} (hy : y ∈ₕ w.trace A F k)
    (a c : Little.Arr A cell) {g : p.V ⟶ₕ p.V} (m : Mobile g)
    (u : (run p a).comp F = (eye p).comp g)
    (v : (run p c).comp F = (eye p).comp (f.comp g)) :
    w.compile f h (w.act a y) = w.act c y := by
  have e : (run p (Little.pair a c)).comp F = (plot f).comp g := by
    apply fork_ext <;> rw [← Hom.comp_assoc, ← engine_comp,plot, ← Hom.comp_assoc]
    · rw [Little.fst_pair,u,fork_fst]
    · rw [Little.snd_pair,v,fork_snd,Hom.comp_assoc]
  have j := w.project k (carries h) _ m e
  have t := w.at_graph h (Sub.leAt_iff.mp (LeAt.of_le j) (Hom.mem_image.mpr ⟨_,hy,rfl⟩))
  rwa [← Hom.comp_apply (w.act left), ← Hom.comp_apply (w.act right),
    ← w.act_comp, ← w.act_comp,left,right, Little.fst_pair,Little.snd_pair] at t
