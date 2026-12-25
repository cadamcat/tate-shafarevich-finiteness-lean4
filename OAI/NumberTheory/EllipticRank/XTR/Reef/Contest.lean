-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ex
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Ramp
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open scoped Classical

def toe (r : G.R) := min 1 r.val / Q 0

/-- Radius at index n (grows as a large power until saturation). -/
def radius (r : G.R) (n : ℕˢ) := min 1 (max 0 (toe r * flex n))

theorem radius_range (r : G.R) (n : ℕˢ) :
    0 ≤ radius r n ∧ radius r n ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

def share (S : Mask) (n : ℕˢ) : ℝˢ :=
  ((n:ℝˢ) + 1/Q 0)^2 / ((HFinset.card S:ℝˢ)+1)^3

theorem share_value (S : Mask) (n : ℕˢ) :
    share S n = ((n:ℝˢ) + 1/Q 0)^2 / ((HFinset.card S:ℝˢ)+1)^3 := rfl

/-- Excess statistic. -/
def echo (Z : Cube V) (r : G.R) (S : Mask) (n : ℕˢ) :=
  ex (Z S) (Z ∅) (G.res (radius r n))

def prize (Z : Cube V) (r : G.R) (S : Mask) (n : ℕˢ) :=
  G.res (share S n) * echo Z r S n ^ 2

abbrev Candidate := Mask ×ᵢ HFin (bank+1)

instance : root.Small (HFin (bank+1)) := Scale.small_hFin (by push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                          let q2 : (Hy ℝ) := hnatCast bank + 1
                                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                          let q6 := Slack 700000000
                                                                          have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                            (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                          let q9 := Tropic.Step.one q5
                                                                          have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                                                          let q12 := Tropic.Step.two q5
                                                                          have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast bank) }) 2
                                                                            (hnatCast bank) 7 rfl rfl
                                                                          have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast bank) }) 0 q9 7 rfl rfl
                                                                          have q15 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast bank) }) 1 q2 7 rfl rfl
                                                                          have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2)
                                                                          have q17 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                          have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast bank) }) (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 7 1)))))) 7 rfl rfl
                                                                          have q29 := fun (q1 : ¬Scale.Mod root q2) => have q20 := (fun (q18 : Tropic.Cmp q5 q12 q2 q9) => Tropic.Mag.finish _ _
                                                                            (@Tropic.Mag.forceOut q5 _ _ _ q9 _ q14 q2 _ q15 q1 q10 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ q15 q9 _ q14 q18 (@Tropic.Step.cmp_z q5 _ q2 q9 q1)
                                                                            (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q23 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (hnatCast bank)) =>
                                                                            have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q14 q20) (Tropic.Pack.spot (Nat.pow 7 2))
                                                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q13 q11) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                            (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) :) :);
                                                                            have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) :);
                                                                            have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (And.right root_cmp) q24 (Tropic.Mag.rootMark q5 (Scale.v root)) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                                            (@Tropic.Mag.weak q5 _ _ q12 q2 _ q15 _ _ q13 (Classical.byContradiction q23) (Tropic.Step.cmp_z q5 (Scale.v root) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                                            have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q15 q1 q10 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                          exact Classical.byContradiction q29))

theorem contest (coarse : ledgerD ≤ G) {Z : Cube V} (lz : Legal Z) (r : G.R) :
    ∃ S n, S ⊆ deck ∧ n ≤ bank ∧ ∀ T, T ⊆ deck → ∀ m, m ≤ bank →
      prize Z r T m ≤ prize Z r S n := by
  let ok (S : Mask) := if S ⊆ deck then S else ∅
  have lok : Legal ok := by exact fun I => plot_fun fun J r x a => plot_ite (plot_internal_forall (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                              (fixed ℕ) Transfer.Prog.empty cols) J)) (plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_forall_proof J_1) (Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ =>
                              ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Col) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)))
                              (plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2)
                              (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Col) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                              (GermKit.U.standard Type) Transfer.Prog.empty Col) deck) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) ‹Plot x› (legal_auto ∅ J)
  have : Nonempty Candidate := by unfold Candidate Mask; (suffices q0 : ∀ (capture : ℕ), ∀ (x12 : ℕ), @Nonempty (@Prod (Finset (Fin capture)) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ x12 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                               (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                               (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               Finset ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset Col) _ (fun i => Finset (Fin (q2 i)))
                                                               (@Transfer.Prog.models_empty q1) q9 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 700000000) q4) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (@instAddHy._proof_1 ℕ instAddNat bank 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
                                                               (@Transfer.Prog.models_empty q1) q5) (@Transfer.tr_std q1 ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (bank + 1) _ (fun i => q4 i + 1)
                                                               (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ (HFin (bank + 1)) _ (fun i => Fin (q4 i + 1)) q10 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :);
                                                               have q16 := (Transfer.tr_nonempty (ProdObj (HFinset Col) (HFin (bank + 1))) _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 (q2 q17) (q4 q17) :);
                                                               (Transfer.doneBase q1 _ (Transfer.finish _ _ q16 q18) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                             exact Transfer.doneClose _ _ q24); intro capture capture); infer_instance
  let offer (c : Candidate) := prize Z r (ok (ifst c)) (hval (isnd c))
  have ms (S : Mask) (n : HFin (bank+1)) : G.Mod (share S (hval n)) := by
    have h : hval n ≤ bank := by (suffices q0 : ∀ (capture : ℕ), ∀ (x16 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), x16.val ≤ capture from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     let q5 := bank + 1
                                     have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 700000000) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat bank 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)
                                       (@Transfer.tr_std q1 ℕ _)) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _
                                       (fun ρ => Fin ρ.2) _ _ q6 :); have q21 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i) + 1)) (q10 : Rep q8.stage n q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@instAddHy._proof_1 ℕ instAddNat bank 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage)
                                       (@Rep.reidx q1 _ _ _ q2 q3 q8)) (@Transfer.tr_std _ ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => q2 (q8.run i) + 1)
                                       (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin q5) _ n _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hval._proof_1 q5 n) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval n) _ (fun i => (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :);
                                       have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bank _ (fun i => q2 (q8.run i)) q15 (Rep.reidx q3 q8) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :);
                                       have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q8.run q18)) (q9 q18) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.discharge _ _ (HFin q5) _ _ q7 q21 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                     exact Transfer.doneClose _ _ q24); clear n; intro capture n); omega
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := share S (hval n)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     let q7 : (Hy ℝ) := hnatCast (hval n)
     let q8 := Q 0
     let q9 := q7 + 1 / q8
     let q10 := q9 ^ 2
     let q11 : (Hy ℝ) := hnatCast (HFinset.card S) + 1
     let q12 := q11 ^ 3
     let q13 := q10 / q12
     let q14 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q15 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
     let q16 := Tropic.Op.inv q5 q8
     let q17 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     let q18 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q17
     let q19 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q18 q15
     let q20 := Tropic.Step.one q5
     have q21 := Tropic.Op.scaleMul _ _ _ (1 / q8) _ _ (Tropic.Op.divRow q5 q20 q8) (Tropic.Op.oneRow q5)
     have q22 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q17
     have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
     have q24 := Tropic.X.NF.scale q5 q16 (1 / q8) q18 q18 0 1 0 0 rfl q21 (Tropic.X.NF.atom q5 q16) q23
     have q25 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q15 q18
     have q26 := Tropic.X.NF.add q5 q7 (1 / q8) q9 q15 q18 q19 (@Eq.refl (Hy ℝ) q9) (Tropic.X.NF.atom q5 q7) q24 q25
     have q27 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q28 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 1 q27
     have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q30 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q17
     have q31 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q7 _ _ _ 1 q30
     have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) q17))
     have q34 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q29 q32 q33
     have q35 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q7 _ _ _ 1 1 q27
     have q36 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
     have q37 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q7 _ _ _ 1 q22
     have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
     have q39 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) q17)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q40 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q38 q36 q39
     have q41 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) q17) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q42 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q43 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) q17)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5)
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
     have q44 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q41 q42 q43
     have q45 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q34 q40 q44
     have q46 := Tropic.X.NF.mul _ q9 q9 q10 _ _ _ (Tropic.Op.powTwo q5 q9) q26 q26 q45
     let q47 := Tropic.Op.inv q5 q12
     let q48 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q48
     have q50 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 1 q49
     have q51 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q7 _ _ _ 1 q50
     have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q51 (@Eq.refl Bool true)
     have q53 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q16 _ _ _ 2 q49
     have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
     have q55 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q7 _ _ _ 2 q49
     have q56 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
     have q57 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) q48)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) q48))
     have q58 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q54 q56 q57
     have q59 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
       (nat_lit 1) q48))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) q48)) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) q48)))
     have q60 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q52 q58 q59
     have q61 := Tropic.X.NF.mul _ q10 _ q13 _ _ _ (Tropic.Op.divRow q5 q10 q12) q46 (@Tropic.X.NF.atom q5 _) q60
     have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) q48) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) q48) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q64 q65 q63
     have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q48)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q66 q67 q63
     have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) q48) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) q48) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q72 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q71
     have q73 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q69 q72 q71
     have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) q48)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q75 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q73 q74 q75
     have q77 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q13) (Tropic.X.NF.atom q5 q2) q61 q76
     have q78 := Tropic.X.D.good _ false q2 true _ _ q77 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q13) (@share_value S _))
     have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q70 q79 q63
     have q81 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q69 q80 q63
     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q81 q74 q63
     have q83 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q84 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q70 q83
     have q85 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q69 q84 q83
     have q86 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q85 q74 q86
     have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Tropic.X.D.good q5 true q9 false q7 q15 (Tropic.X.NF.atom q5 q7) (Cash.NSARules.nat_nonneg (hval n))
     have q95 := fun (q93 : ¬Tropic.Good q5 true false q16) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q8 q16 rfl _ _)
       (@Tropic.Step.sign_cover q5 q16 q93))
     have q96 := Tropic.X.D.good _ _ q9 _ _ _ (Tropic.X.NF.atom q5 q16) (Classical.byContradiction q95)
     have q97 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q92 q96 q25) q26
     have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q15
     have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q105 q106
     have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 (hnatCast bank)) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 (hnatCast bank)) q107
     have q109 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (hval n) bank
     have q110 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q7 (hnatCast bank))) q109 h
     have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q112 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q105 q111 q63
     have q113 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q108 q110) q112
     let q114 := Q 510000000
     have q116 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q117 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q114 q20) (@Iff.refl _) (Q_gap q116)
     have q118 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q114 q20 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q117)
     let q119 := Tropic.Step.cost q5 (Scale.v ledgerD)
     let q120 := Tropic.Op.pow q5 q11 1
     have q121 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 4 (Tropic.Step.cost q5 (Q 509999999)) 45 rfl rfl
     let q122 := Tropic.Mag.join q5 q8 (Q 509999999)
     let q123 := Tropic.Mag.join q5 q122 (Scale.v G)
     have q124 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q123)
     have q125 := Tropic.Mag.marked _ _ _ _ _ q121 (Tropic.Mag.rightMark _ _ _ _ q124)
     have q126 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
     have q127 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509999999) q20) (@Iff.refl _) (Q_gap q126)
     have q128 := Tropic.Mag.weak _ _ _ q6 _ _ (@Tropic.spot_intro q5 _ 3 _ 45 rfl rfl) _ _ q121 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q5 q123)
     have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q20 45 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q125 _ q128)
     have q130 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 1 q20 45 rfl rfl
     have q131 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 3 (Q 509999999) 45 rfl rfl
     have q132 := Tropic.checked q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 1))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))))))) 45 rfl rfl
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ q131 q127 q118 _ q129 q132
     have q135 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q122 _ _ q121 (@Tropic.Mag.rightMark q5 q122 q8 _ (@Tropic.Mag.rootMark q5 q122))) _ (@Tropic.Mag.weak q5 _ q122 q6 _ _ q131 _ _ q121 (Tropic.Step.cost_lb q5 (Q 509999999))
       (Tropic.Step.cmp_z _ _ _ _ q127) (@Tropic.Mag.twoMark q5 q122))
     have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q122 _ (@Tropic.Mag.ofOne q5 _ _ q130)) _ q135
     have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ q131 q127 q118 _ q136 q132
     have q140 := fun (q138 : Tropic.Good q5 false false q119) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q138)
     have q147 := fun (q134 : Tropic.Cmp q5 q6 q119 q20) => have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q119 45 rfl rfl) _ _ q130 q134 q140 (Tropic.Mag.twoMark q5 q122) :); have q142 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q5 _ q122 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q130))) _ q141 :); have q143 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q119 45 rfl rfl) _ q142 (@Tropic.checked q5 _ _ 45 rfl
       (@Eq.refl Bool true)) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q114 45 rfl rfl) _ _ q130 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q117) q143 :);
       have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ (@Tropic.spot_intro q5 _ 5 q114 45 rfl rfl) q117 q118 _ q144 (@Tropic.checked q5 _ _ 45 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q145) :)
     have q148 := Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.cost_ub _ _ q147) q140
     have q149 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q123)
     have q150 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 45 rfl rfl) _ _ q130 coarse q148 q149
     have q151 := Tropic.Mag.plus _ _ _ _ q150 _ (@Tropic.Mag.weak q5 _ q123 q6 q119 _ (@Tropic.spot_intro q5 _ 0 q119 45 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 45 rfl rfl) (Tropic.Step.cost_ub _ _ q147) q140
       (Tropic.Mag.twoMark q5 q123))
     have q152 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q130))) _ q151
     have q153 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q119 45 rfl rfl) _ q152 (@Tropic.checked q5 _ _ 45 rfl (@Eq.refl Bool true))
     have q154 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q114 45 rfl rfl) _ _ q130 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q117) q153
     have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ (@Tropic.spot_intro q5 _ 5 q114 45 rfl rfl) q117 q118 _ q154 (@Tropic.checked q5 _ _ 45 rfl (@Eq.refl Bool true))
     have q160 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 9 q9 45 rfl rfl
     have q161 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 10 q10 45 rfl rfl
     have q164 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 rfl
     have q165 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q166 := Tropic.X.NF.scale q5 q20 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q164
     have q169 := fun (q167 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q167)
     have q170 := Tropic.X.D.good _ _ q20 _ _ _ q166 (Classical.byContradiction q169)
     have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q172 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q170 q171) (Tropic.X.NF.one q5)
     let q173 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q174 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q175 := Tropic.X.NF.add _ (hnatCast (HFinset.card S)) q20 q11 _ _ _ (@Eq.refl (Hy ℝ) q11) (Tropic.X.NF.atom q5 (hnatCast (HFinset.card S))) (Tropic.X.NF.one q5) q174
     have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q176 q177 q63
     have q180 := Tropic.X.D.good q5 true q20 false (hnatCast (HFinset.card S)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast (HFinset.card S))) (Cash.NSARules.nat_nonneg (HFinset.card S))
     have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q182 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q177 q181
     have q183 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q186 := fun (q163 : ¬Tropic.Promo q5 true q20 q11) => have q179 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q20 true q11 q173 q175 q163) q178 :); have q184 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q180 q179 q182) (Tropic.X.NF.one q5) q183 :); (Tropic.Step.cmp_link q5 (Scale.v ledgerD) q114 q20 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Step.sign_zero _ _ q172 q184) :)
     have q187 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186)
     have q188 := Tropic.Step.prod_nz q5 q11 q11 (Tropic.Op.pow q5 q11 2) (Tropic.Op.powTwo q5 q11) (Tropic.Step.cmp_link _ q6 _ _ q187 q118) (Tropic.Step.cmp_link _ q6 _ _ q187 q118)
     have q189 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 11 q11 45 rfl rfl
     have q190 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 12 (Tropic.Op.pow q5 q11 2) 45 rfl rfl
     have q191 := Tropic.Mag.ofMul _ _ _ _ q189 _ _ q189 _ _ q190 (Tropic.Op.powTwo q5 q11) q188
     have q192 := Tropic.Mag.ofUnit _ _ q123 _ (Tropic.Mag.negUnit _ _ _ q191)
     have q196 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q11)
     have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q198 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
     have q200 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast (HFinset.card S)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q201 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q197 q199 q200
     have q202 := Tropic.X.NF.scale q5 q11 q120 q173 q173 0 1 0 0 (@Eq.refl Bool true) q196 q175 q201
     have q204 := fun (q195 : ¬Tropic.Cmp q5 q6 q11 q120) => have q203 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q202 q195) q175 :); (Tropic.Step.cmp_link _ q6 _ _ q187 q118 q203 :)
     have q205 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q204) (Tropic.Step.cmp_link _ q6 _ _ q187 q118)
     have q206 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.powSplit q5 q11 1 2) q205 q188
     have q207 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q5 _ 13 q120 45 rfl rfl) _ _ q190 _ _ (@Tropic.spot_intro q5 _ 14 q12 45 rfl rfl) (Tropic.Op.powSplit q5 q11 1 2) q206
     have q208 := Tropic.Mag.ofUnit _ _ q123 _ (Tropic.Mag.negUnit _ _ _ q207)
     have q209 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 14 q12 45 rfl rfl
     have q210 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 15 q47 45 rfl rfl
     have q211 := Tropic.Mag.ofInv _ _ _ _ q209 _ _ q210 (@Eq.refl (Hy ℝ) q47) q206
     have q212 := Tropic.Mag.ofUnit _ _ q123 _ (Tropic.Mag.negUnit _ _ _ q211)
     have q215 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q123 _ q154 2) _ (@Tropic.Mag.plus q5 _ q123 _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.weak q5 _ q123 q6 q20 _ q130 q11 _ q189 q187 q118
       (Tropic.Mag.twoMark q5 q123)) 3) _ (@Tropic.Mag.weak q5 _ q123 q6 q11 _ q189 q120 _ (@Tropic.spot_intro q5 _ 13 q120 45 rfl rfl) (Classical.byContradiction q204) (Tropic.Step.cmp_link _ q6 _ _ q187 q118)
       (Tropic.Mag.twoMark q5 q123)))
     have q218 := Tropic.X.D.good _ _ q7 _ _ _ (Tropic.X.NF.atom q5 q16) (Classical.byContradiction q95)
     have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q220 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q219 q111 q63
     have q222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14)
     have q223 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q219 q222
     have q224 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q233 := fun (q229 : Tropic.Good q5 false false q8) => have q230 := (Iff.mpr (Tropic.Step.inv_good q5 q8 q16 rfl false false) q229 :); have q231 := (Iff.mp (Tropic.Step.inv_good q5 q8 q16 rfl true true)
       (Tropic.Step.of_zero _ _ true q230) :); (@Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)) q231 :)
     have q234 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 7 q8 45 rfl rfl
     have q235 := Tropic.spot_intro q5 ({ base := 45, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q119) fun h => q20) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => Q 509999999))
                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q114) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h => q8) fun h => q16)))) (Tropic.fork q5 12
       (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q9) fun h => q10) (Tropic.fork q5 11 (fun h => q11) fun h => Tropic.Op.pow q5 q11 2)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => q120) fun h => q12) (Tropic.fork q5 15 (fun h =>
       q47) (Tropic.fork q5 16 (fun h => q13) fun h => q7)))) }) 8 q16 45 rfl rfl
     have q236 := Tropic.Mag.ofInv _ _ _ _ q234 _ _ q235 (@Eq.refl (Hy ℝ) q16) q233
     have q237 := Tropic.Mag.ofUnit _ _ q123 _ (Tropic.Mag.negUnit _ _ _ q236)
     have q241 := Tropic.Mag.strong _ _ q123 _ _ _ q130 _ _ q234 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q118
     have q242 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q241 2) _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.weak q5 _ q123 q6 q20 _ q130 q11 _ q189 q187 q118 (Tropic.Mag.twoMark q5 q123)) 3)
     have q251 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q17)
     have q253 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q253 q224 q63
     have q265 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q266 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q14))
     have q268 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q266 q267
     have q270 := Tropic.Op.subRow q5 (hnatCast bank) (Slack 700000000)
     have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Slack 700000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q272 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q273 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q271 q272
     have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ q270 (Tropic.X.NF.atom q5 (hnatCast bank)) (Tropic.X.NF.atom q5 (Slack 700000000)) q273
     have q275 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) base_cast)
     have q276 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q276 q271 q63
     have q278 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q274 q275) q277
     let q279 := Slack 0
     have q280 := And.left (And.right (And.right (Slack_growth 700000000)))
     have q281 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slack 700000000) q279)) (Tropic.Op.leSub q5 (Slack 700000000) q279) q280
     have q282 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q279 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q283 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Slack 700000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q284 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q282 q283
     have q285 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Slack 700000000) q279) (Tropic.X.NF.atom q5 (Slack 700000000)) (Tropic.X.NF.atom q5 q279) q284
     have q286 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Slack 700000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q286 q282 q63
     have q288 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q285 q281) q287
     have q289 := And.right (And.right (And.right (Slack_growth 0)))
     have q290 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q279 q114)) (Tropic.Op.eqSub q5 q279 q114) q289
     have q291 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q292 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q279 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q293 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q291 q292
     have q294 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q279 q114) (Tropic.X.NF.atom q5 q279) (Tropic.X.NF.atom q5 q114) q293
     have q295 := Tropic.X.D.good _ _ q7 _ _ _ q294 (Tropic.Step.of_zero _ _ true q290)
     have q296 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q279 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q297 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q291 q296 q63
     have q298 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q299 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q296 q298
     have q300 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (Slack 700000000) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q301 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q299 q300
     have q302 := Tropic.X.D.plus _ _ _ _ _ _ q288 (Tropic.X.D.negate _ _ _ _ _ q295 q297) q301
     have q303 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q304 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q286 q303
     have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast bank) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q306 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q304 q305
     have q307 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q291 q222
     have q308 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q276 q307 q222
     have q321 := fun (q1 : ¬Scale.Mod G q2) => have q91 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 q13) => have q62 := (Tropic.X.D.small q5 false q2 true q13 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ)
       (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 2) q48)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 2) q48))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16
       (nat_lit 1) q48)))) q61 q3 :); have q88 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q62 q68) (Tropic.X.D.negate _ _ _ _ _ q78 q82) q87 :); have q90 := (Tropic.X.D.doneNeg _ _ _ _ _ q88
       (Tropic.X.NF.atom q5 q2) q89 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1 q90 :) :); have q103 := (fun (q99 : Tropic.Good q5 false false q9) => have q100 := (Tropic.Step.prod_left q5 q9 q9 q10 (Tropic.Op.powTwo q5 q9) q99 :);
       have q101 := (Tropic.Step.prod_left q5 q10 q47 q13 (Tropic.Op.divRow q5 q10 q12) q100 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1) q101 :) :); have q159 := (fun
       (q156 : Tropic.Good q5 false false q10) => have q157 := (Tropic.Step.prod_left q5 q10 q47 q13 (Tropic.Op.divRow q5 q10 q12) q156 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5
       (Scale.v G) q2 q20 q1) q157 :) :); have q162 := (Tropic.Mag.ofMul _ _ _ _ q160 _ _ q160 _ _ q161 (Tropic.Op.powTwo q5 q9) q159 :); have q193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q123 _ q162) _ q192 :);
       have q194 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.ofOne q5 _ _ q130)) 2) _ q193 :); have q213 := (Tropic.Mag.plus _ _ _ _ q212 _ (@Tropic.Mag.ofUnit q5 _ q123 _
       (@Tropic.Mag.ofMul q5 _ q10 _ q161 q47 _ q210 q13 _ (@Tropic.spot_intro q5 _ 16 q13 45 rfl rfl) (Tropic.Op.divRow q5 q10 q12) (@Tropic.Step.cmp_link q5 q6 q2 q13 (Classical.byContradiction q91) (Tropic.Step.cmp_z q5
       (Scale.v G) q2 q20 q1)))) :); have q214 := (Tropic.Mag.plus _ _ _ _ q194 _ (Tropic.Mag.plus _ _ _ _ q208 _ q213) :); have q238 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q237 2) _ (Tropic.Mag.ofUnit _ _ q123 _ q162) :);
       have q239 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.ofOne q5 _ _ q130)) 6) _ q238 :); have q240 := (Tropic.Mag.plus _ _ _ _ q239 _ (@Tropic.Mag.plus q5 _ q123 _ q192 _
       (@Tropic.Mag.plus q5 _ q123 _ q208 _ q212)) :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q123 _ (@Tropic.Mag.ofMul q5 _ q10 _ q161 q47 _ q210 q13 _ (@Tropic.spot_intro q5 _ 16 q13 45 rfl rfl)
       (Tropic.Op.divRow q5 q10 q12) (@Tropic.Step.cmp_link q5 q6 q2 q13 (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1)))) _ q242 :); have q248 := (fun (q228 : Tropic.Cmp q5 q6 q9 q16) =>
       have q244 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q123 q6 q11 _ q189 q120 _ (@Tropic.spot_intro q5 _ 13 q120 45 rfl rfl) (Classical.byContradiction q204) (Tropic.Step.cmp_link _ q6 _ _ q187 q118)
       (Tropic.Mag.twoMark q5 q123)) _ (@Tropic.Mag.plus q5 _ q123 _ (@Tropic.Mag.weak q5 _ q123 q6 q2 _ (@Tropic.spot_intro q5 _ 6 q2 45 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 16 q13 45 rfl rfl) (Classical.byContradiction q91)
       (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1) (Tropic.Mag.twoMark q5 q123)) _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.weak q5 _ q123 q6 q9 _ q160 q16 _ q235 q228 q103 (Tropic.Mag.twoMark q5 q123)) 2)) :);
       have q245 := (Tropic.Mag.plus _ _ _ _ q240 _ (Tropic.Mag.plus _ _ _ _ q243 _ q244) :); have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ (@Tropic.spot_intro q5 _ 6 q2 45 rfl rfl) q1 q118 _ q245 (@Tropic.checked q5 _ _ 45 rfl
       (@Eq.refl Bool true)) :); have q247 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q155) q246 :); (Tropic.Mag.finish _ _ q247 :) :); have q249 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q5 q16) q248 :);
       have q312 := (fun (q104 : ¬Tropic.Good q5 false false q7) => have q227 := (fun (q217 : ¬Tropic.Promo q5 true q7 q9) => have q221 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q7 true q9 q19 q26 q217) q220 :);
       have q225 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q218 q221 q223) (Tropic.X.NF.atom q5 q7) q224 :); have q226 := (Tropic.Step.sign_zero q5 q7 (Cash.NSARules.nat_nonneg (hval n)) q225 :); (q104 q226 :) :);
       have q256 := (fun (q216 : ¬Tropic.Cmp q5 q6 q9 q7) => have q250 := (Tropic.X.D.small q5 true q9 true q7 q15 (Tropic.X.NF.atom q5 q7) q216 :); have q252 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q250 q111)
       (Tropic.X.D.negate _ _ _ _ _ q249 q219) q251 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q227) (Tropic.X.D.doneNeg _ _ _ _ _ q252 q26 q254) :) :); have q257 := (Tropic.Mag.weak _ _ _ _ _ _ q160 _ _
       (@Tropic.spot_intro q5 _ 17 q7 45 rfl rfl) (Classical.byContradiction q256) q103 (Tropic.Mag.twoMark q5 q123) :); have q263 := (fun (q115 : Tropic.Cmp q5 q6 q7 q114) => have q258 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q257 2) _ (@Tropic.Mag.times q5 _ q123 _ (@Tropic.Mag.weak q5 _ q123 q6 q7 _ (@Tropic.spot_intro q5 _ 17 q7 45 rfl rfl) q114 _ (@Tropic.spot_intro q5 _ 5 q114 45 rfl rfl) q115 q104
       (Tropic.Mag.twoMark q5 q123)) 2) :); have q259 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q123 q6 q2 _ (@Tropic.spot_intro q5 _ 6 q2 45 rfl rfl) q13 _ (@Tropic.spot_intro q5 _ 16 q13 45 rfl rfl)
       (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1) (Tropic.Mag.twoMark q5 q123)) _ q258 :); have q260 := (Tropic.Mag.plus _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q215 _ q259) :);
       have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ (@Tropic.spot_intro q5 _ 6 q2 45 rfl rfl) q1 q118 _ q260 (@Tropic.checked q5 _ _ 45 rfl (@Eq.refl Bool true)) :); have q262 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q133 q155) q261 :); (Tropic.Mag.finish _ _ q262 :) :); have q264 := (Tropic.X.D.small q5 true q7 true q114 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q5) q114 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q114) q263 :); have q269 := (Tropic.X.D.plus _ _ _ _ _ _ q113 (Tropic.X.D.negate _ _ _ _ _ q264 q265) q268 :);
       have q309 := (Tropic.X.D.plus _ _ _ _ _ _ q269 (Tropic.X.D.plus _ _ _ _ _ _ q278 q302 q306) q308 :); have q310 := (Tropic.X.D.doneNeg _ _ _ _ _ q309 (Tropic.X.NF.atom q5 q7) q224 :); have q311 := (Tropic.Step.sign_zero q5 q7
       (Cash.NSARules.nat_nonneg (hval n)) q310 :); (q104 q311 :) :); have q314 := (fun (q98 : Tropic.Cmp q5 q6 q9 q7) => Tropic.Step.cmp_link _ _ _ _ q98 q103 (Classical.byContradiction q312) :);
       have q315 := (Tropic.X.D.small q5 true q9 true q7 q15 (Tropic.X.NF.atom q5 q7) q314 :); have q316 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q315 q111) (Tropic.X.D.negate _ _ _ _ _ q249 q219) q251 :);
       have q317 := (Tropic.Step.sign_zero _ _ q97 (Tropic.X.D.doneNeg _ _ _ _ _ q316 q26 q254) :); have q318 := (Tropic.Step.prod_left q5 q9 q9 q10 (Tropic.Op.powTwo q5 q9) q317 :); have q319 := (Tropic.Step.prod_left q5 q10 q47 q13
       (Tropic.Op.divRow q5 q10 q12) q318 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q20 q1) q319 :)
     exact Classical.byContradiction q321)
  have ofr : Legal offer := by
    have ls : Legal share := by unfold share; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
      ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
      (legal_auto Transfer.Prog.empty J_1) ‹Plot x_1›))) (legal_auto (1 / Q 0) J_1)))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 3) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
      (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
      ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read
      ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ℕ) (fun ρ => Finset.card ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Col) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))) (legal_auto 1 J_1))))))
    have lr : Legal (radius r) := by unfold radius; exact fun I => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
      (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 1) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty 0) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (toe r)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => ℝ)
      (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ)
      (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) ‹Plot x›))) (legal_auto wind J))))))))
    have me n : G.Mod (radius r n) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := radius r n
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          let q6 := Q 510000000
                                          have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q5 q6 true q3)
                                          let q9 := Tropic.Step.one q5
                                          have q10 := Tropic.Step.cmp_link q5 (Scale.v ledgerD) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                          have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 2 (Tropic.Op.sub q5 q2 q9) 7 rfl rfl
                                          have q13 := @Iff.mp (q2 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q9)) (Tropic.Op.leSub q5 q2 q9) (And.right (@radius_range G r n))
                                          have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 0 q9 7 rfl rfl
                                          have q22 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) 1 q2 7 rfl rfl
                                          have q24 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Op.sub q5 q2 q9) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1))))) 7 rfl rfl
                                          have q26 := fun (q1 : ¬Scale.Mod G q2) => have q19 := (fun (q17 : Tropic.Good q5 true true q2) => have q18 := (Tropic.Step.sign_zero q5 q2 (And.left (@radius_range G r n)) q17 :);
                                            (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1 q18 :) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q12 q13) :);
                                            have q16 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 0 q9 7 rfl rfl) q2 _
                                            (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q15 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                            Tropic.Op.sub q5 q2 q9) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 7 2))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q14 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5
                                            (Scale.v G) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q22 q1 q10 _ q23 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                          exact Classical.byContradiction q26)
    change Legal (fun c : Candidate =>
      G.res' _ (ms (ok (ifst c)) (isnd c)) *
        ex (Z (ok (ifst c))) (Z ∅) (G.res' _ (me (hval (isnd c)))) ^ 2)
    exact fun I =>
            plot_fun fun J r_1 x a =>
              Plot.app
                (Plot.app (Scale.legal_mul J)
                  (Plot.app
                    (Plot.app (Scale.legal_res' J)
                      (Plot.app
                        (Plot.app (ls J)
                          (Plot.app (lok J)
                            (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                              (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                              (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                (fun ρ => ρ.1.2 × ρ.2)
                                (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                    (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                      Transfer.Prog.empty Mask)
                                    (HFin (bank + 1)))
                                  J)
                                ‹Plot x›))))
                        (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                          (fun ρ => ↑ρ.2)
                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                            (legal_auto
                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                (bank + 1))
                              J)
                            (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                              (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
                              (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                (fun ρ => ρ.1.2 × ρ.2)
                                (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                    (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                      Transfer.Prog.empty Mask)
                                    (HFin (bank + 1)))
                                  J)
                                ‹Plot x›))))))
                    (plot_proof fun i => ms (ok (ifst (x i))) (isnd (x i)))))
                (Plot.app (Scale.legal_pow 2 J)
                  (Plot.app
                    (Plot.app
                      (Plot.app (Plot.app (legal_ex J) (legal_auto V J))
                        (Plot.app (lz J)
                          (Plot.app (lok J)
                            (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
                              (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                              (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                (fun ρ => ρ.1.2 × ρ.2)
                                (legal_auto
                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                    (GermKit.U.standard Type)
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                      Transfer.Prog.empty Mask)
                                    (HFin (bank + 1)))
                                  J)
                                ‹Plot x›)))))
                      (Plot.app (lz J) (legal_auto ∅ J)))
                    (Plot.app
                      (Plot.app (Scale.legal_res' J)
                        (Plot.app (lr J)
                          (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                            (fun ρ => ↑ρ.2)
                            (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                              (legal_auto
                                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                  (bank + 1))
                                J)
                              (Transfer.Prog.plot_read
                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2)
                                (fun ρ => ρ.2.2)
                                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                  (fun ρ => ρ.1.2 × ρ.2)
                                  (legal_auto
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                      (GermKit.U.standard Type)
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type)
                                        Transfer.Prog.empty Mask)
                                      (HFin (bank + 1)))
                                    J)
                                  ‹Plot x›))))))
                      (plot_proof fun i => me (hval (isnd (x i)))))))
  obtain ⟨c,k⟩ := ofr.exists_max
  refine ⟨ok (ifst c),hval (isnd c),?_,?_,fun T t m h => ?_⟩
  · exact show ok (ifst c) ⊆ deck from by unfold ok; split; assumption; (suffices q0 : ∀ (capture : ℕ) (capture_1 : Finset (Fin capture)) ⦃i : Fin capture⦄, Membership.mem (γ := Finset (Fin capture)) ∅ i → i ∈ capture_1 from (by
                                                                            set_option backward.isDefEq.respectTransparency false in
                                                                            have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 cols q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              ℕ) (fixed ℕ) _ cols _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :);
                                                                              have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
                                                                              have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q30 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset (Fin (q2
                                                                              (q8.run i)))) (q10 : Rep q8.stage deck q9) => have q25 := (fun (q11 : NSA.Obj.El Col) (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → Fin (q2 (q8.run
                                                                              (q12.run i)))) (q14 : Rep q12.stage q11 q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ cols _ (fun i => q2 (q8.run (q12.run i)))
                                                                              (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :);
                                                                              have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q2 (q8.run (q12.run i))))
                                                                              (@Transfer.Prog.models_empty q12.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Col) _ q17 :);
                                                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Col) _ ∅ _ (fun i => ∅) q17 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              ρ.1.2) Col _ q11 _ q13 q19 q14 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              Finset ρ.2) (HFinset Col) _ deck _ (fun i => q9 (q12.run i)) q17 (Rep.reidx q10 q12) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                              ρ.1.2) Col _ q11 _ q13 q22 q14 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q23 :); (Transfer.tr_arrow _ _ _ _ q21 q24 :) :);
                                                                              have q26 := (Transfer.tr_all Col _ (fun ⦃i : NSA.Obj.El Col⦄ => Membership.mem (γ := NSA.Obj.El (HFinset Col)) ∅ i → i ∈ deck) (fun
                                                                              (i : ShelfModel.Sample) ⦃i_1 : Fin (q2 (q8.run i))⦄ => Membership.mem (γ := Finset (Fin (q2 (q8.run i)))) ∅ i_1 → i_1 ∈ q9 i)
                                                                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                                                                              (@Rep.reidx q1 _ _ _ q2 q3 q8))) q25 :); have q28 := (fun (q27 : ShelfModel.Sample) => q0 (q2 (q8.run q27)) (q9 q27) :); (Transfer.doneBase q8.stage _
                                                                              (Transfer.finish _ _ q26 q28) :) :); (Transfer.discharge _ _ Mask _ _ q7 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
                                                                            exact Transfer.doneClose _ _ q33); intro capture capture); simp
  · exact show hval (isnd c) ≤ bank from by (suffices q0 : ∀ (capture : ℕ), ∀ (x18 : ℕ), ∀ (x19 : @Prod (Finset (Fin x18)) (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))), x19.2.val ≤ capture from (by
                                                set_option backward.isDefEq.respectTransparency false in
                                                let q12 := bank + 1
                                                let q15 := HFin q12
                                                have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 700000000) q2) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                  (@instAddHy._proof_1 ℕ instAddNat bank 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)
                                                  (@Transfer.tr_std q1 ℕ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2 i + 1) (@Transfer.Prog.models_empty q1) q11 :);
                                                  have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q39 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 cols q4) => have q6 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℕ) (fixed ℕ) _ cols _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                  (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q8 :);
                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Mask _ (fun i => Finset (Fin (q4 i))) (@Transfer.Prog.models_empty q1) q9 :);
                                                  have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q15 _ (fun i => Fin (q2 i + 1)) q10 q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  ρ.1.2 × ρ.2) _ _ q16 :); have q38 := (fun (q18 : Reidx q1) (q19 : (i : ShelfModel.Sample) → Finset (Fin (q4 (q18.run i))) × Fin (q2 (q18.run i) + 1)) (q20 : Rep q18.stage c q19) =>
                                                  have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat bank 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                  (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx q1 _ _ _ q2 q3 q18)) (@Transfer.tr_std _ ℕ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q2
                                                  (q18.run i) + 1) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Col _ (fun i => Fin (q4 (q18.run i)))
                                                  (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage)
                                                  (@Rep.reidx q1 _ _ _ q4 q5 q18))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ Mask _ (fun i => Finset (Fin (q4 (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ q15 _ (fun i => Fin (q2 (q18.run i) + 1)) q25 (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2)
                                                  (ProdObj Mask q15) _ c _ q19 q26 q20 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Mask q15 c) _ q27 :); have q29 := (@Transfer.Prog.models_push q18.stage
                                                  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q12) (isnd c) (fun i => ⟨PUnit.unit, q2 (q18.run i) + 1⟩) (fun i =>
                                                  (q19 i).2) q22 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 (isnd c)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval
                                                  (isnd c)) _ (fun i => (q19 i).2.val) (@Transfer.Prog.models_empty q18.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bank _ (fun i => q2 (q18.run i)) q31
                                                  (Rep.reidx q3 q18) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q36 := (fun (q34 : ShelfModel.Sample) => q0 (q2 (q18.run q34)) (q4 (q18.run q34))
                                                  (q19 q34) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q33 q36) :) :); (Transfer.discharge _ _ Candidate _ _ q17 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type ℕ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :)
                                                exact Transfer.doneClose _ _ q43); clear c k; intro capture capture c); omega
  · obtain ⟨p,rfl⟩ : ∃ p : HFin (bank+1), hval p = m := by (suffices q0 : ∀ (x21 : ℕ), ∀ (capture : ℕ), (x21 ≤ capture) → @Exists (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun p => p.val = x21) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q12 := bank + 1
                                                               let q16 := HFin q12
                                                               have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                 (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q33 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 700000000) q4) =>
                                                                 have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ bank _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q32 := (fun
                                                                 (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat bank 1) _
                                                                 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q4 q5 q9))
                                                                 (@Transfer.tr_std _ ℕ _)) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q4 (q9.run i) + 1)
                                                                 (@Transfer.Prog.models_empty q9.stage) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q27 := (fun (q15 : NSA.Obj.El q16)
                                                                 (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q17.run i)) + 1)) (q19 : Rep q17.stage q15 q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℕ) (fixed ℕ) _ bank _ (fun i => q4 (q9.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q9) q17) :); have q21 := (Transfer.Prog.models_push _
                                                                 (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q20 (@Transfer.tr_std q17.stage ℕ 1) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (@instAddHy._proof_1 ℕ instAddNat bank 1) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q4 (q9.run (q17.run i)) + 1)
                                                                 (@Transfer.Prog.models_empty q17.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q16 _ q15 _ q18 q23 q19 :);
                                                                 have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q12 q15) _ q24 :); (Transfer.tr_eq _ _ (hval q15) _ _ _ q25 (Rep.reidx (Rep.reidx q3 q9) q17) :) :);
                                                                 have q28 := (Transfer.tr_ex q16 _ (fun p => hval p = m) (fun i p => p.val = q2 (q9.run i)) q14 q27 :); have q30 := (fun (q29 : ShelfModel.Sample) => q0 _ _ (q10 q29) :);
                                                                 (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q28 q30) :) :); (Transfer.dischargeProof _ _ _ h _ q8 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q1 Type ℕ) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q35 :)
                                                               exact Transfer.doneClose _ _ q37); clear m h; intro m capture h); exact ⟨⟨_,by omega⟩,rfl⟩
    simpa [offer,ok,t] using k (ipair T p)

/-- Tilt maximizer, with data for zooming in at the winning radius. -/
structure Winner (V : C.Obj) (f : File) where
  Z : Cube V
  r : G.R
  S : Mask
  n : ℕˢ
  coarse : ledgerD ≤ G
  raw : Raw f Z r
  subset : S ⊆ deck
  cap : n ≤ bank
  best : ∀ T, T ⊆ deck → ∀ m, m ≤ bank → prize Z r T m ≤ prize Z r S n

theorem winner (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V) (f : File) :
    ∃ W, Stack V W ∧ Nonempty (Winner W f) := by
  obtain ⟨W,Z,r,s,h⟩ := raw coarse go np f
  obtain ⟨S,n,d,b,m⟩ := contest coarse h.legal r
  exact ⟨W,s,⟨⟨_,_,_,_,coarse,h,d,b,m⟩⟩⟩
