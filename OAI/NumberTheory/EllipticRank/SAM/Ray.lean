-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
abbrev Page (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℝ
abbrev Meter (I : NSA.Obj.{0}) := Page I ⟶ᵢ fixed ℕ
/-- Read the first arm on input pages, second arm on output/control pages. -/
abbrev Ray (I : NSA.Obj.{0}) := Meter I ×ᵢ Meter I

variable {I D A : NSA.Obj.{0}} {X Z : C.Obj}
variable {c : Clock G} {P p B : ℝˢ} {h : G.R}

def unit (c : Clock G) : ℝˢ := (c.M : ℝˢ)⁻¹
open scoped Clock

def fits (P : ℝˢ) (x : Page I) : Prop := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ℝ) (fun ρ => ∀ (i : (delta% (delta% (delta% ρ.1).1).2)), |(delta% (delta% ρ.1).2) i| ≤ (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Page I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty I) x) P)

theorem fits_iff {x : Page I} : fits P x ↔ ∀ i, |x i| ≤ P := by (suffices q0 : ∀ {x4 : Type}, ∀ {x5 : x4 → ℝ}, ∀ {x6 : ℝ}, @Iff (∀ (i : x4), |x5 i| ≤ x6) (∀ (i : x4), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
                                                                   (x5 i)) x6) from (by
                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                    have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
                                                                      (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q46 := (fun (q7 : Reidx q1)
                                                                      (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage x q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                                      (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ)
                                                                      (Page I) _ x _ q8 q12 q9 :); have q44 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage P q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                      (fixed ℝ) _ P _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.1.2), |ρ.1.2 i| ≤ ρ.2) _ _ q14 :); have q39 := (fun (q16 : NSA.Obj.El I)
                                                                      (q17 : Reidx q7.stage) (q18 : (i : ShelfModel.Sample) → q2 (q7.run (q17.run i))) (q19 : Rep q17.stage q16 q18) =>
                                                                      have q20 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (ieval x q16) :); have q28 := (fun (q21 : ShelfModel.Stage) => have q26 := (fun
                                                                      (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q21 (ieval x q16) q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval x q16) _ q22
                                                                      (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q24 (@Transfer.tr_std q21 Type ℝ) :);
                                                                      (Transfer.doneBase q21 _ q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℝ) q26 :) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                      (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q7) q17) :);
                                                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q29 (@Transfer.tr_std q17.stage Type ℝ) :);
                                                                      have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed ℝ)) _ x _ (fun i => q8 (q17.run i)) q30 (Rep.reidx q9 q17) :);
                                                                      have q32 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q16 _ q18 q31 q19 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                                                      (fixed ℝ) x q16) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval x q16) _ (fun i => q8 (q17.run i) (q18 i))
                                                                      (@Transfer.Prog.models_empty q17.stage) q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q28) _ q34 :);
                                                                      have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|ieval x q16|) _ (fun i => |q8 (q17.run i) (q18 i)|) (@Transfer.Prog.models_empty q17.stage)
                                                                      (Transfer.rep_rewrite _ _ _ q20 _ _ q35) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ P _ (fun i => q10 (q17.run i)) q36 (Rep.reidx q11 q17) :);
                                                                      (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :) :); have q40 := (@Transfer.tr_all q7.stage I (fun i => q2 (q7.run i)) (fun i => |ieval x i| ≤ P)
                                                                      (fun i i_1 => |q8 i i_1| ≤ q10 i) (Rep.reidx q3 q7) q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => @q0 (q2 (q7.run q41)) (q8 q41) (q10 q41) :);
                                                                      have q43 := (Transfer.finish _ _ (Transfer.tr_iff (fits P x) _ _ _ q15 q40) q42 :); (Transfer.doneBase q7.stage _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                      (@Transfer.tr_std q7.stage Type ℝ) q44 :) :); (Transfer.discharge _ _ (Page I) _ _ q6 q46 :) :);
                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q47 :)
                                                                    exact Transfer.doneClose _ _ q49); clear I P fits_iff x; intro I x P); rfl

/-- Natural readings interpreted in units of 1/M. Pose gives magnitude
bound B and momentum error bound B/M after interpretation. -/
structure Pose (c : Clock G) (P B : ℝˢ) (w : Ray I) : Prop where
  left {x} : fits P x → (ifst w x : ℝˢ) ≤ B * c.M
  right {x} : fits P x → (isnd w x : ℝˢ) ≤ B * c.M
  law {x y z} : fits P x → fits P y → fits P z →
    (∀ i, |x i - (z i + y i)| ≤ unit c) →
    |(ifst w x : ℝˢ) - (isnd w z + (isnd w y : ℝˢ))| ≤ B

/-- Phase growth allowed. -/
structure Room (c : Clock G) (B : ℝˢ) : Prop where
  low : 1 ≤ B
  mod : B ≼ₐ[(c.S : ℝˢ)] 1

theorem Room.modG (g : Room c B) : G.Mod B := by (set_option backward.isDefEq.respectTransparency false in
                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                  let q4 := Tropic.Step.one q3
                                                  have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                  have q7 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G))
                                                    fun h => B) }) 1 (Scale.v G) 7 rfl rfl
                                                  have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G))
                                                    fun h => B) }) 2 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                                  have q9 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.S c)) (Scale.v G))
                                                  have q10 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q8 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q6) q9
                                                  have q11 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (@Tropic.Mag.rootMark q3 _))) _ q10
                                                  have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q11
                                                  have q13 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G))
                                                    fun h => B) }) 0 q4 7 rfl rfl
                                                  have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.S c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                                  have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                    B) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                  have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G))
                                                    fun h => B) }) 3 B 7 rfl rfl
                                                  have q18 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.S c)) (Scale.v G))
                                                  have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3 (Scale.v G)) fun h =>
                                                    B) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                  have q23 := fun (q1 : ¬Scale.Mod G B) => have q5 := (Tropic.Step.cmp_link q3 (hnatCast (Clock.S c)) B q4 (mod g) (Tropic.Step.cmp_z q3 (Scale.v G) B q4 q1) :);
                                                    have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q7 q14 q5 _ q12 q15 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q13 (mod g) (Tropic.Step.cmp_z q3 (Scale.v G) B q4 q1)
                                                    (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q17 q1 q5 _ q19 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                                                  exact Classical.byContradiction q23)

theorem Room.cap (g : Room c B) {n : ℕˢ} (l : (n : ℝˢ) ≤ B * c.M) :
    n ≤ c.M^2 := by (set_option backward.isDefEq.respectTransparency false in
                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                     let q5 := Tropic.Step.two q4
                     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q7 := Tropic.Step.one q4
                     have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                     have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                     have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩)
                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                     have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :);
                       (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                     have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                     have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                     let q19 : (Hy ℝ) := hnatCast (Clock.S c)
                     have q20 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                     let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                     let q22 := q21 ^ 2
                     let q23 := B * q21
                     let q24 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q19) fun h => Tropic.Step.cost q4 q19)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q21)
                       fun h => q22) (Tropic.fork q4 5 (fun h => B) fun h => q23)) }
                     have q25 := Tropic.spot_intro q4 q24 2 (Tropic.Step.cost q4 q19) 13 rfl rfl
                     let q26 := Tropic.Mag.join q4 (hnatCast (Clock.q c)) q19
                     have q27 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q24 1 q19 13 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q4 q26)
                     have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q27
                     have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 13 rfl rfl))) _ q28
                     have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q18 _ q29
                       (@Tropic.checked q4 q24 _ 13 rfl rfl)
                     have q31 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q21 q7) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                     have q32 := Tropic.Step.prod_nz q4 q21 q21 q22 (Tropic.Op.powTwo q4 q21) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q31)
                     have q33 := Tropic.Mag.ofMul q4 q24 q21 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q24 3 q21 13 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q4 q24 3 q21 13 rfl rfl) q22
                       (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q4 q24 4 q22 13 rfl rfl) (Tropic.Op.powTwo q4 q21) q32
                     have q34 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q33)
                     let q38 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                     have q39 := Tropic.Op.aliasEq q4 q38 q22 (Cash.NSARules.nat_pow (Clock.M c) 2)
                     let q40 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                     have q41 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q40
                     have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                     have q43 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) q21 _ _ _ 1 1 q9
                     have q44 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                     have q45 := Tropic.X.NF.mul _ q21 q21 q22 _ _ _ (Tropic.Op.powTwo q4 q21) (Tropic.X.NF.atom q4 q21) (Tropic.X.NF.atom q4 q21) q44
                     let q46 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q40
                     have q47 := Tropic.X.NF.scale q4 q22 q38 q46 q46 0 1 0 0 (@Eq.refl Bool true) q39 q45 q42
                     have q50 := fun (q37 : ¬Tropic.Cmp q4 q5 q22 q38) => have q48 := (Tropic.X.D.small q4 false q22 false q38 q46 q47 q37 :);
                       (Tropic.Step.prod_nz q4 q21 q21 q22 (Tropic.Op.powTwo q4 q21) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.X.D.donePos _ _ _ _ q48 q45) :)
                     let q52 : (Hy ℝ) := hnatCast n
                     have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     let q56 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q52 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                     have q57 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q56)
                     have q58 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q55 q57
                     have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q52 q38) (Tropic.X.NF.atom q4 q52) q47 q58
                     have q61 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) B 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                     have q62 := @Cash.Proof.preR _ (Tropic.X.NF.setup q4) q21 _ _ _ 1 q61
                     have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                     let q64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) B 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                     let q65 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q64
                     have q66 := Tropic.X.NF.mul q4 B q21 q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) B 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf
                       (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) q65 (@Eq.refl (Hy ℝ) q23) (Tropic.X.NF.atom q4 B)
                       (Tropic.X.NF.atom q4 q21) q63
                     have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q69 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q70 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q64) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q56) q65 (@Cash.Proof.z (Hy ℝ)
                       (Tropic.X.NF.setup q4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q56) q69 q57
                     have q71 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q52 q23) (Tropic.X.NF.atom q4 q52) q66 q70
                     have q72 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q52 q23)) (Tropic.Op.leSub q4 q52 q23) l
                     have q73 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q74 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                     have q75 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q69 q73 q74
                     have q76 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q22 _ _ _ q71 q72) q75
                     have q77 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q56)
                     have q78 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q69 q77
                     have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q40)
                     have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q73 q79
                     have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q91 := Tropic.Mag.rightMark q4 q26 (hnatCast (Clock.q c)) q19 (Tropic.Mag.rootMark q4 q26)
                     have q98 := fun (q1 : ¬n ≤ Clock.M c ^ 2) => have q54 := (fun (q51 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q52 q38)) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q4 _ _ n _) (@Tropic.Step.sign_cover q4 _ q51)) :);
                       have q60 := (Tropic.X.D.good _ _ q22 _ _ _ q59 (Classical.byContradiction q54) :); have q87 := (fun (q36 : ¬Tropic.Promo q4 true q22 q23) => have q68 := (Tropic.X.D.negate q4 true q22 q65 (@Cash.Proof.leaf (Hy ℝ)
                       (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q64) (Tropic.X.D.lack q4 q22 true q23 q65 q66 q36) q67 :); have q81 := (Tropic.X.D.plus _ _ _ _ _ _ q60 (Tropic.X.D.plus _ _ _ _ _ _ q68 q76 q78) q80 :);
                       have q82 := (Tropic.X.D.good q4 true q38 true q22 q46 q45 (Tropic.X.D.doneNeg _ _ _ _ _ q81 q45 q55) :); have q84 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q82 q83) q47 q55 :);
                       have q85 := (Tropic.Step.sign_zero q4 q38 (trop_hnatCast (Clock.M c ^ 2)) q84 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q32 q85 :) :); have q88 := (Tropic.Step.promo_cmp _ _ _ _
                       (Classical.byContradiction q87) :); have q90 := (fun (q35 : Tropic.Good q4 false false B) => Tropic.Step.cmp_link _ q5 _ _ q88 q32 (Tropic.Step.prod_left q4 B q21 q23 rfl q35) :);
                       have q92 := (Tropic.Mag.weak q4 q24 q26 q19 B (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q4 q24 5 B 13 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q4 q24 0 q7 13 rfl rfl)
                       (mod g) q90 q91 :); have q93 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q24 4 q22 13 rfl rfl) _ _ (Tropic.spot_intro q4 q24 6 q23 13 rfl rfl) q88 q32 (Tropic.Mag.twoMark q4 q26) :);
                       have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q24 q26 _ (@Tropic.Mag.ofMul q4 q24 B _ (Tropic.spot_intro q4 q24 5 B 13 rfl rfl) q21 _ (Tropic.spot_intro q4 q24 3 q21 13 rfl rfl) q23 _
                       (@Tropic.spot_intro q4 q24 6 q23 13 (@Eq.refl (Hy ℝ) q23) rfl) (@Eq.refl (Hy ℝ) q23) (@Tropic.Step.cmp_link q4 q5 q22 q23 q88 q32))) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.plus _ _ _ _ q34 _ q92) _ q94 :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q24 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q4 q24 3 q21 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                       (@And.right _ _ (@Clock.M_trigger G c))) q18 _ q95 (@Tropic.checked q4 q24 _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q96) :)
                     exact Classical.byContradiction q98)

namespace Screen
variable (s : Screen A V)

def capRay (c : Clock G) (x : A ⟶ᵢ fixed ℕ) : A ⟶ᵢ fixed ℕ :=
  Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) × ℕ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ a => min ((delta% (delta% ρ.1).2) a) ((delta% ρ.2) ^ 2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℕ) (Arr A (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) x) (Clock.M c)) (Arr A (fixed ℕ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.M c) q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q6 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6
         (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℕ) (q11 : Rep q9.stage x q10) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         ρ.2 → ℕ) (Arr A (fixed ℕ)) _ x _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q2 (q9.run i)) q13 (Rep.reidx q3 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q12 (@Transfer.tr_std q9.stage Type ℕ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
         ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) ((fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2) : ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) → ρ.1.1.2 → ℕ)) :) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) (Arr A (fixed ℕ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty A) x) (Clock.M c)) (Arr A (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q10 i⟩, q2 (q9.run i)⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr A
         (fixed ℕ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
       exact Transfer.doneClose _ _ q24))

set_option maxHeartbeats 4000000 in
def warm (c : Clock G) (x : A ⟶ᵢ fixed ℕ) :=
  s.ink (mu := by (set_option backward.isDefEq.respectTransparency false in
        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
        have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
        have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 0 (Tropic.Step.one q4) 9 rfl rfl
        have q8 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q7)
        have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
        have q10 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 2 (hnatCast (Clock.M c)) 9 rfl rfl
        have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) 1 ((hnatCast (Clock.M c))⁻¹) 9 rfl rfl
        have q12 := Tropic.Mag.ofInv _ _ _ _ q10 _ _ q11 (@Eq.refl (Hy ℝ) ((hnatCast (Clock.M c))⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q9)
        have q13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q12)
        have q14 := Tropic.Mag.plus _ _ _ _ q13 _ (@Tropic.Mag.strong q4 _ _ _ _ _ q7 _ _ q10 q9 q6)
        have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q8 2) _ q14
        have q16 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => (hnatCast (Clock.M c))⁻¹) fun h => hnatCast (Clock.M c)) }) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
        have q18 := fun (q1 : ¬Scale.Mod G (unit c)) => have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q11 q1 q6 _ q15 q16 :); (Tropic.Mag.finish _ _ q17 :)
        exact Classical.byContradiction q18)) (c.M^2) (capRay c x) (by (suffices q0 : ∀ {A : Type} (x : A → ℕ) (capture : ℕ) (a : A), (fun a => min (x a) (capture ^ 2)) a ≤ capture ^ 2 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           let q4 := GermKit.U.standard Type
                                                                           let q11 := Arr A (fixed ℕ)
                                                                           have q40 := fun (q18 : ShelfModel.Stage) => have q38 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 (Clock.M c) q19) => have q36 := (fun
                                                                             (q21 : ShelfModel.Sample → Type) (q22 : Rep q18 A q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q21
                                                                             (@Transfer.Prog.models_empty q18) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q23
                                                                             (@Transfer.tr_std q18 Type ℕ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q18)
                                                                             (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → ℕ) (q28 : Rep q26.stage x q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
                                                                             q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             ρ.2 → ℕ) q11 _ x _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q19 (q26.run i)) q30
                                                                             (Rep.reidx q20 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q29 (@Transfer.tr_std q26.stage Type ℕ) :);
                                                                             have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q26.stage
                                                                             ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2)) (Transfer.Prog.push
                                                                             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) q11
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) x) (Clock.M c)) q11 (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run i)⟩, q27 i⟩, q19
                                                                             (q26.run i)⟩) q31 q33 :); (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ q11 _ _ q25 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                             (@Transfer.tr_std q18 (Type 1) Type) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q38 :)
                                                                           have q50 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
                                                                           have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q5
                                                                             (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q61 := (fun (q8 : Reidx q1)
                                                                             (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℕ) (q10 : Rep q8.stage x q9) => have q59 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q8.stage
                                                                             (Clock.M c) q12) => have q54 := (fun (q14 : NSA.Obj.El A) (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)))
                                                                             (q17 : Rep q15.stage q14 q16) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i)))
                                                                             (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q11 _ x _ (fun i => q9
                                                                             (q15.run i)) q41 (Rep.reidx q10 q15) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q12 (q15.run i)) q42
                                                                             (Rep.reidx q13 q15) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q15.stage Type ℕ) :); have q46 := (@Transfer.Prog.models_push q15.stage
                                                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (capRay c x) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, ℕ⟩) (fun i a =>
                                                                             min (q9 (q15.run i) a) (q12 (q15.run i) ^ 2)) q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q14 _ q16 q46 q17 :);
                                                                             have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (capRay c x) q14) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                             (fixed ℕ) _ (ieval (capRay c x) q14) _ (fun i => min (q9 (q15.run i) (q16 i)) (q12 (q15.run i) ^ 2)) (@Transfer.Prog.models_empty q15.stage) q48 :);
                                                                             have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                             (Rep.reidx q13 q15) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c ^ 2) _ (fun i => q12 (q15.run i) ^ 2) q49
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q51) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :) :); have q55 := (@Transfer.tr_all q8.stage A
                                                                             (fun i => q2 (q8.run i)) (fun a => ieval (capRay c x) a ≤ Clock.M c ^ 2) (fun i a => min (q9 i a) (q12 i ^ 2) ≤ q12 i ^ 2) (Rep.reidx q3 q8) q54 :);
                                                                             have q57 := (fun (q56 : ShelfModel.Sample) => @q0 (q2 (q8.run q56)) (q9 q56) (q12 q56) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q55 q57) :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q59 :) :); (Transfer.discharge _ _ q11 _ _ q7 q61 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                                                                           exact Transfer.doneClose _ _ q64); clear A s warm x; intro A x capture); exact fun _ => min_le_right ..)
    (unit c) (by (set_option backward.isDefEq.respectTransparency false in
                  let q2 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                  let q6 := Tropic.Step.two q5
                  have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q8 := Tropic.Step.one q5
                  have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                  have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                  have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                    (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                  have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :);
                    (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                  have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                  have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                  have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                  let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                  let q22 := q21 ^ 2
                  let q23 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G))) (Tropic.fork q5 4 (Tropic.fork q5 3
                    (fun h => q2) fun h => q21) (Tropic.fork q5 5 (fun h => q22) fun h => Tropic.Step.cost q5 q21)) }
                  have q24 := Tropic.spot_intro q5 q23 1 (Scale.v G) 15 rfl rfl
                  have q25 := Tropic.spot_intro q5 q23 2 (Tropic.Step.cost q5 (Scale.v G)) 15 rfl rfl
                  let q26 := Tropic.Mag.join q5 q21 (Scale.v G)
                  have q27 := Tropic.Mag.weak _ _ _ q6 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q5 q26)
                  have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q27
                  have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 15 rfl rfl))) _ q28
                  have q30 := @Iff.mp _ (¬Tropic.Cmp q5 q21 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                  have q31 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                  have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ q24 q30 q19 _ q29 q31
                  have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl)
                  have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q21 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                  have q35 := Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34)
                  have q36 := Tropic.Mag.ofMul q5 q23 q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q22 (Tropic.Pack.spot
                    (Nat.pow 15 5)) (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Tropic.Op.powTwo q5 q21) q35
                  have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q33) _ (Tropic.Mag.ofUnit _ _ q26 _ q36)
                  have q38 := Tropic.spot_intro q5 q23 6 (Tropic.Step.cost q5 q21) 15 rfl rfl
                  have q39 := Tropic.Mag.leftMark q5 q26 q21 (Scale.v G) (Tropic.Mag.rootMark q5 q26)
                  have q40 := Tropic.Mag.marked q5 q23 q26 q21 (Tropic.Pack.spot (Nat.pow 15 6)) q38 q39
                  have q41 := Tropic.Mag.times q5 q23 q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q40 2
                  have q44 := Tropic.Op.aliasEq q5 q2 q22 (Cash.NSARules.nat_pow (Clock.M c) 2)
                  have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                  have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                  have q47 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 1 q10
                  have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                  have q49 := Tropic.X.NF.mul _ q21 q21 q22 _ _ _ (Tropic.Op.powTwo q5 q21) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q21) q48
                  let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                  have q51 := Tropic.X.NF.scale q5 q22 q2 q50 q50 0 1 0 0 (@Eq.refl Bool true) q44 q49 q46
                  have q54 := fun (q43 : ¬Tropic.Cmp q5 q6 q22 q2) => have q52 := (Tropic.X.D.small q5 false q22 false q2 q50 q51 q43 :);
                    (Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.X.D.donePos _ _ _ _ q52 q49) :)
                  have q57 := fun (q42 : ¬Tropic.Cmp q5 q6 q2 q22) => have q55 := (Tropic.X.D.small q5 false q2 false q22 q50 q49 q42 :);
                    (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35 (Tropic.X.D.donePos _ _ _ _ q55 q51) :)
                  have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35
                  have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Classical.byContradiction q57) q58 (Tropic.Mag.twoMark q5 q26)
                  have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q23 q26 _ (@Tropic.Mag.weak q5 q23 q26 q6 q21 _ (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) _ _ q38 (@Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34)
                    (Tropic.Mag.twoMark q5 q26)) 2) _ q59
                  have q61 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q41 _ q60)
                  have q64 := fun (q1 : ¬Scale.Mod G q2) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) q1 q19 _ q61 (@Tropic.checked q5 q23 _ 15 rfl
                    (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q62) :)
                  exact Classical.byContradiction q64))

set_option maxHeartbeats 4000000 in
def cold (c : Clock G) (x : A ⟶ᵢ fixed ℕ) :=
  s.ink (mu := by (set_option backward.isDefEq.respectTransparency false in
        let q2 := -unit c
        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
        let q6 := Tropic.Step.one q5
        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
        let q9 : (Hy ℝ) := hnatCast (Clock.M c)
        let q10 := Tropic.Step.zero q5
        let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => q9) (Tropic.fork q5 3 (fun h => q9⁻¹) fun h => q10)) }
        have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl)
        have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q12) 2
        have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q9 q6) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
        have q15 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q5 q11 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 (q9⁻¹) 11 rfl rfl) (@Eq.refl (Hy ℝ) (q9⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q14)
        have q16 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q15)
        have q17 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q9 11 rfl rfl) q14 q8
        have q19 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q2 _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 (q9⁻¹) 11 rfl rfl) q10 _
          (@Tropic.spot_intro q5 q11 4 q10 11 rfl rfl) (@Tropic.Op.negRow q5 _)))
        have q20 := Tropic.Lin.ofGood _ _ false q2 true _ _ (Tropic.spot_intro q5 q11 4 q10 11 rfl rfl) (@Eq.refl (Hy ℝ) q10)
        have q28 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 11 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
        have q30 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (fun (q18 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9⁻¹) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 (q9⁻¹) 11 rfl rfl) q18 :);
          have q22 := (Tropic.Lin.plus q5 q11 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q20 (Tropic.Pack.spot (Nat.pow 11 3)) q21 :); have q23 := (Tropic.Lin.plus q5 q11 false q2 (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
          (Tropic.Pack.spot (Nat.pow 11 3))) q22 :); (Tropic.Lin.finish q5 q11 false q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
          (Nat.pow 11 3)))) q23 0 (@Tropic.checked q5 q11 _ 11 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :); have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3
          (q9⁻¹) 11 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q13 _ q16) _
          (Tropic.Mag.plus _ _ _ _ q17 _ q26) :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) q1 q8 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
        exact Classical.byContradiction q30)) (c.M^2) (capRay c x) (by (suffices q0 : ∀ {A : Type} (x : A → ℕ) (capture : ℕ) (a : A), (fun a => min (x a) (capture ^ 2)) a ≤ capture ^ 2 from (by
                                                                           set_option backward.isDefEq.respectTransparency false in
                                                                           let q4 := GermKit.U.standard Type
                                                                           let q11 := Arr A (fixed ℕ)
                                                                           have q40 := fun (q18 : ShelfModel.Stage) => have q38 := (fun (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q18 (Clock.M c) q19) => have q36 := (fun
                                                                             (q21 : ShelfModel.Sample → Type) (q22 : Rep q18 A q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q21
                                                                             (@Transfer.Prog.models_empty q18) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q23
                                                                             (@Transfer.tr_std q18 Type ℕ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q35 := (fun (q26 : Reidx q18)
                                                                             (q27 : (i : ShelfModel.Sample) → q21 (q26.run i) → ℕ) (q28 : Rep q26.stage x q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
                                                                             q21 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q22 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             ρ.2 → ℕ) q11 _ x _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q19 (q26.run i)) q30
                                                                             (Rep.reidx q20 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q29 (@Transfer.tr_std q26.stage Type ℕ) :);
                                                                             have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q26.stage
                                                                             ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2)) (Transfer.Prog.push
                                                                             ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) q11
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) x) (Clock.M c)) q11 (fun i => ⟨⟨⟨PUnit.unit, q21 (q26.run i)⟩, q27 i⟩, q19
                                                                             (q26.run i)⟩) q31 q33 :); (Transfer.doneBase q26.stage _ q34 :) :); (Transfer.discharge _ _ q11 _ _ q25 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                             (@Transfer.tr_std q18 (Type 1) Type) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℕ) q38 :)
                                                                           have q50 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
                                                                           have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q5
                                                                             (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q61 := (fun (q8 : Reidx q1)
                                                                             (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℕ) (q10 : Rep q8.stage x q9) => have q59 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q8.stage
                                                                             (Clock.M c) q12) => have q54 := (fun (q14 : NSA.Obj.El A) (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → q2 (q8.run (q15.run i)))
                                                                             (q17 : Rep q15.stage q14 q16) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q15.run i)))
                                                                             (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q11 _ x _ (fun i => q9
                                                                             (q15.run i)) q41 (Rep.reidx q10 q15) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q12 (q15.run i)) q42
                                                                             (Rep.reidx q13 q15) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q15.stage Type ℕ) :); have q46 := (@Transfer.Prog.models_push q15.stage
                                                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (capRay c x) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, ℕ⟩) (fun i a =>
                                                                             min (q9 (q15.run i) a) (q12 (q15.run i) ^ 2)) q45 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q14 _ q16 q46 q17 :);
                                                                             have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) (capRay c x) q14) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                             (fixed ℕ) _ (ieval (capRay c x) q14) _ (fun i => min (q9 (q15.run i) (q16 i)) (q12 (q15.run i) ^ 2)) (@Transfer.Prog.models_empty q15.stage) q48 :);
                                                                             have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                             (Rep.reidx q13 q15) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c ^ 2) _ (fun i => q12 (q15.run i) ^ 2) q49
                                                                             (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q51) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :) :); have q55 := (@Transfer.tr_all q8.stage A
                                                                             (fun i => q2 (q8.run i)) (fun a => ieval (capRay c x) a ≤ Clock.M c ^ 2) (fun i a => min (q9 i a) (q12 i ^ 2) ≤ q12 i ^ 2) (Rep.reidx q3 q8) q54 :);
                                                                             have q57 := (fun (q56 : ShelfModel.Sample) => @q0 (q2 (q8.run q56)) (q9 q56) (q12 q56) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q55 q57) :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q59 :) :); (Transfer.discharge _ _ q11 _ _ q7 q61 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q62 :)
                                                                           exact Transfer.doneClose _ _ q64); clear A s cold x; intro A x capture); exact fun _ => min_le_right ..)
    (-unit c) (by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : (Hy ℝ) := hnatCast (Clock.M c ^ 2)
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.two q5
                   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q8 := Tropic.Step.one q5
                   have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                   have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                   have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                   have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :);
                     (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                   have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                   have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                   have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                   let q21 : (Hy ℝ) := hnatCast (Clock.M c)
                   let q22 := q21 ^ 2
                   let q23 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => Scale.v G) fun h => Tropic.Step.cost q5 (Scale.v G))) (Tropic.fork q5 4 (Tropic.fork q5 3
                     (fun h => q2) fun h => q21) (Tropic.fork q5 5 (fun h => q22) fun h => Tropic.Step.cost q5 q21)) }
                   have q24 := Tropic.spot_intro q5 q23 1 (Scale.v G) 15 rfl rfl
                   have q25 := Tropic.spot_intro q5 q23 2 (Tropic.Step.cost q5 (Scale.v G)) 15 rfl rfl
                   let q26 := Tropic.Mag.join q5 q21 (Scale.v G)
                   have q27 := Tropic.Mag.weak _ _ _ q6 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q5 q26)
                   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (@Tropic.Mag.rootMark q5 _))) _ q27
                   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 15 rfl rfl))) _ q28
                   have q30 := @Iff.mp _ (¬Tropic.Cmp q5 q21 (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                   have q31 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                   have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ q24 q30 q19 _ q29 q31
                   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl)
                   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.S c)) q21 q8) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                   have q35 := Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34)
                   have q36 := Tropic.Mag.ofMul q5 q23 q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) q22 (Tropic.Pack.spot
                     (Nat.pow 15 5)) (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Tropic.Op.powTwo q5 q21) q35
                   have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q33) _ (Tropic.Mag.ofUnit _ _ q26 _ q36)
                   have q38 := Tropic.spot_intro q5 q23 6 (Tropic.Step.cost q5 q21) 15 rfl rfl
                   have q39 := Tropic.Mag.leftMark q5 q26 q21 (Scale.v G) (Tropic.Mag.rootMark q5 q26)
                   have q40 := Tropic.Mag.marked q5 q23 q26 q21 (Tropic.Pack.spot (Nat.pow 15 6)) q38 q39
                   have q41 := Tropic.Mag.times q5 q23 q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q40 2
                   have q44 := Tropic.Op.aliasEq q5 q2 q22 (Cash.NSARules.nat_pow (Clock.M c) 2)
                   have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                   have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                   have q47 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q21 _ _ _ 1 1 q10
                   have q48 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q47 rfl
                   have q49 := Tropic.X.NF.mul _ q21 q21 q22 _ _ _ (Tropic.Op.powTwo q5 q21) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 q21) q48
                   let q50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 2 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                   have q51 := Tropic.X.NF.scale q5 q22 q2 q50 q50 0 1 0 0 (@Eq.refl Bool true) q44 q49 q46
                   have q54 := fun (q43 : ¬Tropic.Cmp q5 q6 q22 q2) => have q52 := (Tropic.X.D.small q5 false q22 false q2 q50 q51 q43 :);
                     (Tropic.Step.prod_nz q5 q21 q21 q22 (Tropic.Op.powTwo q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.X.D.donePos _ _ _ _ q52 q49) :)
                   have q57 := fun (q42 : ¬Tropic.Cmp q5 q6 q2 q22) => have q55 := (Tropic.X.D.small q5 false q2 false q22 q50 q49 q42 :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35 (Tropic.X.D.donePos _ _ _ _ q55 q51) :)
                   have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q35
                   have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q22 15 rfl rfl) (Classical.byContradiction q57) q58 (Tropic.Mag.twoMark q5 q26)
                   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q23 q26 _ (@Tropic.Mag.weak q5 q23 q26 q6 q21 _ (Tropic.spot_intro q5 q23 4 q21 15 rfl rfl) _ _ q38 (@Tropic.Step.cost_lb q5 q21) (Tropic.Step.cmp_z _ _ _ _ q34)
                     (Tropic.Mag.twoMark q5 q26)) 2) _ q59
                   have q61 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q41 _ q60)
                   have q64 := fun (q1 : ¬Scale.Mod G q2) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q2 15 rfl rfl) q1 q19 _ q61
                     (@Tropic.checked q5 q23 _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q62) :)
                   exact Classical.byContradiction q64))

set_option maxHeartbeats 20000000 in
theorem legal_warm : Legal (s.warm c) := by unfold warm; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ink s J) (legal_auto (Clock.M c ^ 2) J) :) (Transfer.Prog.plot_read
                                                                                                   ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2)) (Transfer.Prog.plot_push
                                                                                                   ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) (legal_auto
                                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) a) (legal_auto (Clock.M c) J))) :)
                                                                                                   (plot_proof fun i => warm._proof_1 c (x i)) :) (legal_auto (unit c) J) :) (plot_proof fun i => warm._proof_2 c) :) (plot_proof fun i =>
  warm._proof_3 c) :)
set_option maxHeartbeats 20000000 in
theorem legal_cold : Legal (s.cold c) := by unfold cold; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ink s J) (legal_auto (Clock.M c ^ 2) J) :) (Transfer.Prog.plot_read
                                                                                                   ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2)) (Transfer.Prog.plot_push
                                                                                                   ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) (legal_auto
                                                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) a) (legal_auto (Clock.M c) J))) :)
                                                                                                   (plot_proof fun i => warm._proof_1 c (x i)) :) (legal_auto (-unit c) J) :) (plot_proof fun i => warm._proof_2 c) :) (plot_proof fun i =>
  cold._proof_1 c) :)

theorem axis_heat (c : Clock G) (x : A ⟶ᵢ fixed ℕ) : Axis (s.warm c x) (s.cold c x) :=
  (s.paint_ink ..).axis (s.paint_ink ..) (by simp)

variable {x : A ⟶ᵢ fixed ℕ}

set_option maxHeartbeats 4000000 in
private theorem cap_eq (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) (a) :
    capRay c x a = x a := by
  have l := g.cap (bound a)
  (suffices q0 : ∀ {A : Type} {x : A → ℕ} (a : A) (capture : ℕ), x a ≤ capture ^ 2 → (fun a => min (x a) (capture ^ 2)) a = x a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q11 := Arr A (fixed ℕ)
      have q23 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 (Clock.M c)
      have q51 := fun (q29 : ShelfModel.Stage) => have q49 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q29 (Clock.M c) q30) => have q47 := (fun (q32 : ShelfModel.Sample → Type) (q33 : Rep q29 A q32) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q32 (@Transfer.Prog.models_empty q29) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q34
        (@Transfer.tr_std q29 Type ℕ) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q46 := (fun (q37 : Reidx q29) (q38 : (i : ShelfModel.Sample) → q32 (q37.run i) → ℕ) (q39 : Rep q37.stage x q38) =>
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q32 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q33 q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → ℕ) q11 _ x _ q38 q40 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q30 (q37.run i)) q41 (Rep.reidx q31 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q40 (@Transfer.tr_std q37.stage Type ℕ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (@Transfer.Prog.fits q37.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) × ℕ) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => min (ρ.1.2 a) (ρ.2 ^ 2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℕ)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℕ) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) x) (Clock.M c)) q11 (fun i => ⟨⟨⟨PUnit.unit, q32 (q37.run i)⟩, q38 i⟩, q30 (q37.run i)⟩) q42 q44 :);
        (Transfer.doneBase q37.stage _ q45 :) :); (Transfer.discharge _ _ q11 _ _ q36 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) Type) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q49 :)
      have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q5 (@Transfer.tr_std q1 Type ℕ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q69 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → ℕ) (q10 : Rep q8.stage x q9) => have q67 := (fun (q12 : Reidx q8.stage) (q13 : (i : ShelfModel.Sample) → q2 (q8.run (q12.run i))) (q14 : Rep q12.stage a q13) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q8) q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q17 (@Transfer.tr_std q12.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q11 _ x _ (fun i => q9 (q12.run i)) q18 (Rep.reidx q10 q12) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q13 q19 q14 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ieval x a) _ (fun i => q9 (q12.run i) (q13 i)) (@Transfer.Prog.models_empty q12.stage) q21 :); have q65 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q12.stage (Clock.M c) q15) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c ^ 2) _ (fun i =>
        q15 i ^ 2) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q24) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q25 :); have q64 := (fun (q27 : Reidx q12.stage) (q28 : ∀ (i : ShelfModel.Sample), q9 (q12.run
        (q27.run i)) (q13 (q27.run i)) ≤ q15 (q27.run i) ^ 2) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q12.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q12) q27) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℕ) q11 _ x _ (fun i => q9 (q12.run (q27.run i))) q52 (Rep.reidx (Rep.reidx q10 q12) q27) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q15 (q27.run i)) q53 (Rep.reidx q16 q27) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q52 (@Transfer.tr_std q27.stage Type ℕ) :); have q57 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) (fixed ℕ)) (capRay c x) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q12.run (q27.run i)))⟩, ℕ⟩) (fun i a => min (q9 (q12.run (q27.run i)) a) (q15
        (q27.run i) ^ 2)) q56 q55 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ (fun i => q13 (q27.run i)) q57 (Rep.reidx q14 q27) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ)
        (capRay c x) a) _ q58 :); have q60 := (Transfer.tr_eq _ _ (ieval (capRay c x) a) (ieval x a) _ _ q59 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ (@Transfer.Prog.models_push _ _ _ A _ a _ _
        (@Transfer.Prog.models_push _ _ _ q11 _ x _ _ q56 (Rep.reidx (Rep.reidx q10 q12) q27)) (Rep.reidx q14 q27))) :); have q62 := (fun (q61 : ShelfModel.Sample) => q0 _ _ (q28 q61) :); (Transfer.doneBase q27.stage _
        (Transfer.finish _ _ q60 q62) :) :); (Transfer.dischargeProof _ _ _ l _ q26 q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q65 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q8) q67 :) :);
        (Transfer.discharge _ _ q11 _ _ q7 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :)
      exact Transfer.doneClose _ _ q72); clear A x cap_eq bound a l; intro A x a capture l); exact min_eq_left l

theorem warm_paint (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    s.Paint (fun a => unit c * x a) (s.warm c x) :=
  (s.paint_ink ..).congr fun a => by rw [cap_eq g bound]

theorem cold_paint (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    s.Paint (fun a => -unit c * x a) (s.cold c x) :=
  (s.paint_ink ..).congr fun a => by rw [cap_eq g bound]

theorem warm_box (g : Room c B) (bound : ∀ a, (x a : ℝˢ) ≤ B * c.M) :
    (s.warm c x).box B := by
  refine (s.warm_paint g bound).box (fun a => ?_) g.modG
  rw [abs_of_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         have q3 := Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) ((hnatCast (Clock.M c))⁻¹) (hnatCast (ieval x a)) (unit c * hnatCast (ieval x a)) rfl false false
                           (@Iff.mpr _ _ (@Tropic.Step.inv_good _ _ _ rfl _ _) (@Cash.NSARules.nat_nonneg _)) (Cash.NSARules.nat_nonneg (ieval x a))
                         have q4 := fun (q1 : ¬0 ≤ unit c * hnatCast (ieval x a)) => q1 q3
                         exact Classical.byContradiction q4)),unit, inv_mul_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 : (Hy ℝ) := hnatCast (Clock.M c)
                                                                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) q2 (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                                                         have q8 := fun (q5 : Tropic.Good q4 true true q2) => have q6 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (Clock.M c)) q5 :);
                                                                                           (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                                                                                         have q9 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q8
                                                                                         exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q9))), mul_comm]
  exact bound a

end Screen

namespace Rig
variable (r : Rig I D c X Z)

def read (w : Ray I) := icomp (ifst w) r.x

def warm (w : Ray I) : X.Flag := r.sx.warm c (r.read w)
def cold (w : Ray I) : X.Flag := r.sx.cold c (r.read w)
/-- Return, with flags painted from positive- and negative-sign readings
(capped, immaterial under Room, Pose and Laser bounds). -/
def spin (w : Ray I) := ringBack (r.warm w) (r.cold w)
def fee (w : Ray I) := width (r.warm w) (r.cold w)
def work (w : Ray I) := energy (r.warm w) (r.cold w)

theorem legal_warm : Legal r.warm := by unfold warm; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Screen.legal_warm r.sx J) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty r.A) (Page I)) (fixed ℕ)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (Arr (Page I) (fixed ℕ))) (Meter I)) J) a))) (legal_auto r.x J)))
theorem legal_cold : Legal r.cold := by unfold cold; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Screen.legal_cold r.sx J) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) × (ρ.1.1.1.2 → ρ.1.1.2)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.2) (fun ρ => ρ.1.2 ∘ ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty r.A) (Page I)) (fixed ℕ)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (Arr (Page I) (fixed ℕ))) (Meter I)) J) a))) (legal_auto r.x J)))
theorem legal_spin : Legal r.spin := by unfold spin; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_ringBack J) (legal_auto X J)) (Plot.app (legal_warm r J) a)) (Plot.app (legal_cold r J) a)
theorem legal_fee : Legal r.fee := by unfold fee; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_width J) (legal_auto X J)) (Plot.app (legal_warm r J) a)) (Plot.app (legal_cold r J) a)
theorem legal_work : Legal r.work := by unfold work; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_energy J) (legal_auto X J)) (Plot.app (legal_warm r J) a)) (Plot.app (legal_cold r J) a)

theorem axis (w) : Axis (r.warm w) (r.cold w) := r.sx.axis_heat ..

theorem spin_tr (w F) : (r.spin w F).tr = F.tr := (r.axis _).tr _

theorem fee_nonneg (w F) : 0 ≤ r.fee w F := (r.axis _).width_nonneg _

@[simp] theorem read_eq (w a) : r.read w a = ifst w (r.x a) := icomp_apply ..

variable {r}

namespace Laser
variable (L : r.Laser P p h)

include L in
theorem page (a) : fits P (r.x a) := fits_iff.mpr (L.bound_x a)

variable {w : Ray I}
include L

theorem safe (pose : Pose c P B w) (a) : (r.read w a : ℝˢ) ≤ B * c.M := by
  rw [read_eq]; exact pose.left (L.page a)

theorem warm (room : Room c B) (pose : Pose c P B w) :
    r.sx.Paint (fun a => unit c * r.read w a) (r.warm w) :=
  r.sx.warm_paint room (L.safe pose)

theorem cold (room : Room c B) (pose : Pose c P B w) :
    r.sx.Paint (fun a => -unit c * r.read w a) (r.cold w) :=
  r.sx.cold_paint room (L.safe pose)

theorem warm_norm (room : Room c B) (pose : Pose c P B w) :
    (r.warm w).norm ^ 2 ≤ G.res B ^ 2 * G.res P :=
  (norm_box (r.sx.warm_box room (L.safe pose)) room.modG).trans
    (mul_le_mul_of_nonneg_left L.dim_x (sq_nonneg _))

end Laser
end Rig
end OAI.NumberTheory.EllipticRank.SAM
