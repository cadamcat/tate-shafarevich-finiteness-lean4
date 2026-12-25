-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

import OAI.NumberTheory.ShaFiniteness.Direct.Contain
public import OAI.NumberTheory.ShaFiniteness.Activation.Iris
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
public import OAI.NumberTheory.ShaFiniteness.Activation.Fresh

/-!
# Projectors through an Eye

Adding spectator offsets commutes exactly with reduction if the
input already splits over the blocks; hence we can cancel these
offsets after reduction too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory in
lemma Grade.dist_push_sq_of_inf {X Y : Type*} [Flags X] [Flags Y]
    {c : ℝ} {f : Obj X → Obj Y} (p : Grade c f) {x y : X}
    (h : ∀ s t, f (cut x s ⊓ cut y t) = f (cut x s) ⊓ f (cut y t)) :
    dist (push f x : Y) (push f y) ^ 2 = c * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x]
  refine dist_sq_of_displ p.nonneg (displ_scale_of_call p.nonneg fun t => ?_)
  rw [call, call, ← integral_gap_cut, ← integral_gap_cut, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [cut_shift, cut_shift, p.toPush.cut_push, p.toPush.cut_push]
  rw [gap, gap, ← h, p.len_eq, p.len_eq, mul_sub]

namespace Board.Eye

open OAI.NumberTheory.RankCircuits NSA Stage Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s : Stamp}
variable {P : Board D W s} (e : P.Eye)

lemma trace_inf_range {A : D.Bop} (a : e.Valid A) (p : A * A = A)
    {X} (hx : (P.act A).Stable X) :
    e.trace (X ⊓ (P.act A).range) = e.trace X ⊓ e.trace (P.act A).range := by
  have r : P.act A * P.act A = P.act A := by rw [← P.act_mul a.rat a.rat, p]
  have t : e.see A * e.see A = e.see A := by rw [← e.see_mul a a, p]
  have hy : (e.see A).Stable (e.trace X) := e.map_trace_le a hx
  rw [← Hom.map_eq_inf r hx, ← e.range_projector a p, ← Hom.map_eq_inf t hy]
  exact (e.map_trace_projector a p hx).symm

omit [W.Sound] in
lemma valid_mask (f) : e.Valid (D.lift (Op.mask f)) :=
  Script.valid_mask _

lemma trace_mask (f) :
    e.trace (P.vert (Op.mask f)).range = (e.see (D.lift (Op.mask f))).range :=
  (e.range_projector (e.valid_mask _) (funext fun _ => Op.mask_idem _)).symm

lemma map_trace_mask {T : D.Bop} (h : e.Valid T)
    {p q : IPred D.S}
    (k : ∀ σ, ∃ A, (T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
      ∀ x y g, A.coeff x y g ≠ 0 → y ∈ p → x ∈ q) :
    (e.see T).map (e.trace (P.vert (Op.mask p)).range) ≤
      e.trace (P.vert (Op.mask q)).range := by
  have l := e.valid_mask p
  have r := e.valid_mask q
  let V := T * D.lift (Op.mask p)
  let B := D.lift (Op.mask q)
  have eq : e.see V = e.see (B * V) := by
    apply e.see_congr (h.mul l) (r.mul (h.mul l))
    rw [← one_sub_mul]
    intro σ
    obtain ⟨A,d,k⟩ := k σ
    have a := (d.mul_right (l.integral _)).mul_left ((Script.Bop.Valid.one.sub r).integral σ)
    rw [sub_mul, mul_sub] at a
    rw [show (1-B) σ * (A * _) = 0 from by
      change (1 - Op.mask q) * (A * Op.mask p) = 0
      rw [sub_mul, one_mul, Op.mask_mul_eq_of_coeff k, sub_self], sub_zero] at a
    exact a
  rw [e.trace_mask, e.trace_mask, ← Hom.map_top, ← Hom.mul_map, ← e.see_mul h l,
    eq, e.see_mul r (h.mul l), Hom.mul_map]
  exact Hom.map_le_range ..

variable [FlagTheory.{1}]
variable {ι : Type} [Fintype ι] {b : D.S ⟶ᵢ fixed ι} {x y : F P.obj.Cut}
local notation "B" => P.specAction.blocks b

lemma map_iris_flag {T : D.Bop} (h : e.Valid T)
    {a : ι → ℝ} {d : ℝ}
    (k : ∀ σ, ∃ A, (T σ - A).DivAt D.n (D.emb e.v.2 σ) e.precision ∧
      ∀ x y g, A.coeff x y g ≠ 0 → (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) × (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => a ((delta% (delta% (delta% ρ.1).1).2)
        (delta% (delta% ρ.1).2)) ≤ a ((delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) + d) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) × (delta% (delta% ρ.1).2)) (fun ρ =>
        (delta% (delta% (delta% ρ.1).1).2)) D.S (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ι)) (fun ρ => (delta% (delta% ρ.1).2)) D.S (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ι) (Arr D.S
        (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% D.5)) b) y) x)))
    (t) :
    (e.see T).map (cut (e.iris ((B).flag a)) t) ≤ cut (e.iris ((B).flag a)) (t-d) := by
  rw [e.cut_iris, e.cut_iris, P.specAction.cut_blocks_flag, P.specAction.cut_blocks_flag]
  refine e.map_trace_mask h (fun σ => ?_)
  obtain ⟨A,v,q⟩ := k σ
  refine ⟨A,v, fun x y g hx => ?_⟩
  have i := q x y g hx
  (suffices qqq0 : ∀ (capture : Type) {b : capture → ι} (y x : capture), a (b y) ≤ a (b x) + d → (fun x => b x ∈ {i | t ≤ a i}) y → (fun x => b x ∈ {i | t - d ≤ a i}) x from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq24 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ι) (Arr D.S (fixed ι)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D.S) b
      have qq25 := @Op.blocks._proof_1 D.S ι b ({i | t ≤ a i})
      let qq26 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ {i | t ≤ a i}) qq24 (IPred D.S) qq25
      have qq35 := @Op.blocks._proof_1 D.S ι b ({i | t - d ≤ a i})
      let qq36 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ι)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x ∈ {i | t - d ≤ a i}) qq24 (IPred D.S) qq35
      have qq55 := fun (qq1 : ShelfModel.Stage) => have qq53 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 D.S qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ qq2
        (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ι) _ (fun i => ι) qq4 (@Transfer.tr_std qq1 Type ι) :); have qq6 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq5 :); have qq51 := (fun (qq7 : Reidx qq1) (qq8 : (i : ShelfModel.Sample) → qq2 (qq7.run i) → ι) (qq9 : Rep qq7.stage b qq8) => have qq49 := (fun (qq10 : Reidx qq7.stage)
        (qq11 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq10.run i))) (qq12 : Rep qq10.stage y qq11) => have qq47 := (fun (qq13 : Reidx qq10.stage) (qq14 : (i : ShelfModel.Sample) → qq2 (qq7.run (qq10.run (qq13.run i))))
        (qq15 : Rep qq13.stage x qq14) => have qq16 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq7) qq10) qq13 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq10.run
        (qq13.run i)))) (@Transfer.Prog.models_empty qq13.stage) qq16 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ι) (Arr D.S (fixed ι)) _ b _ (fun i => qq8 (qq10.run (qq13.run i))) qq17 (Rep.reidx
        (Rep.reidx qq9 qq10) qq13) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) D.S _ y _ (fun i => qq11 (qq13.run i)) qq18 (Rep.reidx qq12 qq13) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) D.S _ x _ qq14 qq19 qq15 :); have qq21 := (Transfer.Prog.tr_readProp _ (fun ρ => a (ρ.1.1.2 ρ.1.2) ≤ a (ρ.1.1.2 ρ.2) + d) _ _ qq20 :); have qq46 := (fun (qq22 : Reidx qq13.stage) (qq23 : ∀ (i : ShelfModel.Sample), a (qq8
        (qq10.run (qq13.run (qq22.run i))) (qq11 (qq13.run (qq22.run i)))) ≤ a (qq8 (qq10.run (qq13.run (qq22.run i))) (qq14 (qq22.run i))) + d) => have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ qq25 _
        (@Transfer.Prog.models_push _ _ _ _ _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq22.stage) (@Rep.reidx _ _ _ D.S _ qq16 qq22)) (@Rep.reidx _ _ _ b _ (Rep.reidx
        (Rep.reidx qq9 qq10) qq13) qq22)) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D.S _ (fun i => qq2 (qq7.run (qq10.run (qq13.run (qq22.run i))))) (@Transfer.Prog.models_empty qq22.stage)
        (Rep.reidx qq16 qq22) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) qq28 (@Transfer.tr_std qq22.stage Type Prop) :);
        have qq30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed Prop)) _ qq26 _ (fun i x => qq8 (qq10.run (qq13.run (qq22.run i))) x ∈ {i | t ≤ a i}) qq29 qq27 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) D.S _ y _ (fun i => qq11 (qq13.run (qq22.run i))) qq30 (Rep.reidx (Rep.reidx qq12 qq13) qq22) :); have qq32 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed Prop) qq26 y) _ qq31 :);
        have qq33 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq26 y) _ (fun i => qq8 (qq10.run (qq13.run (qq22.run i))) (qq11 (qq13.run (qq22.run i))) ∈ {i | t ≤ a i})
        (@Transfer.Prog.models_empty qq22.stage) qq32 :); have qq34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq33 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr D.S (fixed Prop)) _ qq36 _ (fun i x => qq8
        (qq10.run (qq13.run (qq22.run i))) x ∈ {i | t - d ≤ a i}) qq29 (@Transfer.Prog.rep_read _ _ _ _ qq24 _ qq35 _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ qq28 (@Rep.reidx _ _ _ b _ (Rep.reidx (Rep.reidx qq9 qq10) qq13) qq22))) :);
        have qq38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D.S _ x _ (fun i => qq14 (qq22.run i)) qq37 (Rep.reidx qq15 qq22) :); have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D.S (fixed Prop) qq36 x) _ qq38 :);
        have qq40 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval qq36 x) _ (fun i => qq8 (qq10.run (qq13.run (qq22.run i))) (qq14 (qq22.run i)) ∈ {i | t - d ≤ a i}) (@Transfer.Prog.models_empty qq22.stage) qq39 :);
        have qq41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ qq40 :); have qq42 := (Transfer.tr_arrow (y ∈ qq26) (x ∈ qq36) _ _ qq34 qq41 :); have qq44 := (fun (qq43 : ShelfModel.Sample) => qqq0 _ _ _ (qq23 qq43) :);
        (Transfer.doneBase qq22.stage _ (Transfer.finish _ _ qq42 qq44) :) :); (Transfer.dischargeProof _ _ _ i _ qq21 qq46 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq7) qq10) qq47 :) :); (Transfer.discharge _ _ _ _ _
        (Rep.reidx qq3 qq7) qq49 :) :); (Transfer.discharge _ _ (Arr D.S (fixed ι)) _ _ qq6 qq51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq53 :)
      exact Transfer.doneClose _ _ qq55); clear b map_iris_flag k q x y hx i; intro capture b y x i)
  exact fun hy => sub_le_iff_le_add.mpr (le_trans hy i)

lemma iris_block (hx : (B).Fits x) (z) :
    e.iris (cadd x ((B).flag z)) = cadd (e.iris x) (e.iris ((B).flag z)) := by
  apply e.grade.toPush.push_cadd
  apply e.grade.dist_push_sq_of_inf
  intro s t
  rw [P.specAction.cut_blocks_flag]
  apply e.trace_inf_range (e.valid_mask _) (funext fun _ => Op.mask_idem _)
  let U := {i | t ≤ z i}
  change (P.vert (Op.blocks b U)).Stable (cut x s)
  classical
  rw [← U.coe_toFinset, ← Op.finset_sum_block, P.specAction.sum (fun _ _ => Op.rat_block ..)]
  exact Hom.sum_map_le fun i _ => (P.specAction.blocks_split _ _).mp (hx s) i

private lemma dist_add_le (hx : (B).Fits x) (hy : (B).Fits y) (z) :
    dist (e.iris ((B).add x z)) (e.iris ((B).add y z)) ≤ dist (e.iris x) (e.iris y) := by
  rw [hx.add_eq_cadd, hy.add_eq_cadd, e.iris_block hx, e.iris_block hy]
  exact (dist_cadd_le ..).trans_eq (by rw [dist_self, add_zero])

lemma dist_iris_block (hx : (B).Fits x) (hy : (B).Fits y) (z) :
    dist (e.iris (cadd x ((B).flag z))) (e.iris (cadd y ((B).flag z))) =
      dist (e.iris x) (e.iris y) := by
  rw [← hx.add_eq_cadd, ← hy.add_eq_cadd]
  apply (e.dist_add_le hx hy z).antisymm
  have h := e.dist_add_le ((B).fits_add x z) ((B).fits_add y z) (-z)
  rwa [Blocks.add_add, Blocks.add_add, add_neg_cancel, hx.add_zero, hy.add_zero] at h

end Board.Eye
end OAI.NumberTheory.ShaFiniteness
