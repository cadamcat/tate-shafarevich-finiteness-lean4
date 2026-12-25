-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Projector
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Slice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

open Dither
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

namespace Room

def fixedCut (pos : 0 < V.dim) (z : V.Sub) : (room Ω pos).Cut := ⟨fun _ => z,by exact fun I => plot_fun fun J r x a => legal_auto z J⟩

theorem legal_fixedCut : Legal (fixedCut (Ω:=Ω) pos) := by unfold fixedCut; exact fun (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => Obj.Sub V) (fun (i : NSA.Obj.El ↑I) (x : Obj.Sub V) => Cut (room Ω pos)) C.zoneSpace (Space.hom
                                                             (internalSpace Dyn) C.zoneSpace) (fun (i : NSA.Obj.El ↑I) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : Obj.Sub V) => Cut.instLawHomInternalSpaceDynZoneSpace) (fun
                                                             (i : NSA.Obj.El ↑I) (z : Obj.Sub V) =>
                                                             { val := fun (x : NSA.Obj.El (room Ω pos).Ω) => z, legal := (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty
                                                                 (NSA.Obj.El Ω)] {V : HX.Obj C} (pos : 0 < dim V) (z : Obj.Sub V) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I)
                                                                 (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I)
                                                                 (x : NSA.Obj.El (room Ω pos).Ω) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => z) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I))
                                                                 (x : NSA.Obj.El ↑J → NSA.Obj.El (room Ω pos).Ω) (a : Plot x) => @legal_auto (Obj.Sub V) C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal z J) pos z }) fun (J : Probe)
                                                             (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj.Sub V) (a : Plot x) => @Plot.app J (fun (i : NSA.Obj.El ↑J) => Legal fun (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) (fun
                                                             (i : NSA.Obj.El ↑J) (x : Legal fun (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) => Cut (room Ω pos)) (trivialSpace Unit) (Space.hom (internalSpace Dyn) C.zoneSpace) (fun
                                                             (i : NSA.Obj.El ↑J) => instLawTrivialSpaceUnit (Legal fun (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i)) (fun (i : NSA.Obj.El ↑J) (x : Legal fun (x_1 : NSA.Obj.El (room Ω pos).Ω) =>
                                                             x i) => Cut.instLawHomInternalSpaceDynZoneSpace) (fun (i : NSA.Obj.El ↑J) => Cut.mk fun (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) (@Plot.app J (fun (i : NSA.Obj.El ↑J) =>
  (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Sub ((room Ω pos).V w)) (fun (i : NSA.Obj.El ↑J) (x : (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Sub ((room Ω pos).V w)) => Legal x → Cut (room Ω pos)) (Space.hom (internalSpace Dyn) C.zoneSpace)
  (Space.hom (trivialSpace Unit) (Space.hom (internalSpace Dyn) C.zoneSpace)) (fun (i : NSA.Obj.El ↑J) => instLawForallHom) (fun (i : NSA.Obj.El ↑J) (x : (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Sub ((room Ω pos).V w)) => instLawForallHom)
  (fun (x : NSA.Obj.El ↑J) => Cut.mk) (Cut.legal_mk J) (fun (i : NSA.Obj.El ↑J) (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) (@plot_fun J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El
  (room Ω pos).Ω) => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑J)
  (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J))
                                                                      (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El (room Ω pos).Ω) (a_1 : Plot x_1) => @Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (fun (i : NSA.Obj.El ↑J_1)
                                                                        (x : NSA.Obj.El ↑J) => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun (i : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (i : NSA.Obj.El ↑J_1)
                                                                        (x : NSA.Obj.El ↑J) => Sub.instLawZoneSpace) (fun (x_2 : NSA.Obj.El ↑J_1) => x) (@Plot.asLegal J (fun (i : NSA.Obj.El ↑J) => Obj.Sub V) C.zoneSpace (fun
                                                                        (i : NSA.Obj.El ↑J) => Sub.instLawZoneSpace) x a J_1) (fun (i : NSA.Obj.El ↑J_1) => ieval r i) (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J_1) (fun
                                                                        (i x : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J_1) (fun
                                                                        (i x : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (x : NSA.Obj.El ↑J_1) => ieval r) (legal_ieval_const r J_1) (fun (i : NSA.Obj.El ↑J_1) => i)
                                                                        (plot_id J_1)))) (fun (i : NSA.Obj.El ↑J) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty (NSA.Obj.El Ω)] {V : HX.Obj C} (pos : 0 < dim V) (z : Obj.Sub V) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => z) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (room Ω pos).Ω) (a : Plot x) => @legal_auto (Obj.Sub V) C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal z J) pos (x i)) (@plot_proof J (fun (i : NSA.Obj.El ↑J) => Legal fun (x_1 : NSA.Obj.El (room Ω pos).Ω) => x i) fun (i : NSA.Obj.El ↑J) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty (NSA.Obj.El Ω)] {V : HX.Obj C} (pos : 0 < dim V) (z : Obj.Sub V) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Sub V) (internalSpace Dyn) C.zoneSpace (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Sub.instLawZoneSpace) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => z) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (room Ω pos).Ω) (a : Plot x) => @legal_auto (Obj.Sub V) C.zoneSpace Sub.instLawZoneSpace Sub.instAllLegal z J) pos (x i))
theorem fixed_val (z) (w : Ω) : fixedCut pos z w = z := rfl

/-- Half-density criterion on mixed cuts. -/
structure Half (a b : (room Ω pos).Cut) (ε : G.R) : Prop where
  low : 1 - ε ≤ a.dim + b.dim
  high (z) : let u := fixedCut (Ω:=Ω) pos z; (a ⊓ u).dim + (b ⊓ u).dim ≤ u.dim + ε

variable {p : G.R}

variable {a b : (room Ω pos).Cut} {ε : G.R}

theorem Half.stable (h : Half a b ε) :
    Stable (deal a b) (ε * V.dim/2) := by
  apply stable_deal a.legal b.legal
  · have l := h.low; unfold Cut.dim mean at l; rw [room_mass] at l
    rw [@ravg_add]; swap; · exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a J)) a_1)
    swap; · exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b J)) a)
    rw [← add_div] at l
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := dim V / 2
     let q4 := ε * dim V
     let q5 := q4 / 2
     let q6 := q3 - q5
     let q7 := ravg fun x => Sub.dim (a.val x)
     let q8 := ravg fun x => Sub.dim (b.val x)
     let q9 := q7 + q8
     let q10 := q9 / 2
     have q12 := @Scale.instIsStrictOrderedRingR G
     let q13 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q12 }
     let q14 := Tropic.Op.sub q13 q6 q10
     let q18 := Tropic.Op.inv q13 (dim V)
     have q19 := Tropic.Op.ltNot q13 (Tropic.Step.zero q13) (dim V)
     have q21 := fun (q17 : Tropic.Good q13 false false q18) => @Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos (@Iff.mp _ _ (@Tropic.Step.inv_good q13 _ q18 rfl _ _) (@Tropic.Step.of_zero q13 q18 _ q17))
     have q27 := fun (q25 : ¬Tropic.Good q13 true false q18) => @Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos (@Iff.mp _ _ (@Tropic.Step.inv_good q13 _ q18 rfl _ _) (@Tropic.Step.sign_cover q13 q18 q25))
     let q29 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q18 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     have q30 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q29
     have q31 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q7 _ _ _ 1 q30
     have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
     have q33 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q8 _ _ _ 1 q30
     have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
     let q35 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q7 (nat_lit 1) q29
     let q36 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q8 (nat_lit 1) q29
     have q37 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q35) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q36)
     have q38 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q32 q34 q37
     let q39 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     let q40 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q39
     let q41 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q8 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     let q42 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q41
     have q43 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q40 q42
     let q44 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q40 q42
     have q45 := Tropic.X.NF.add q13 q7 q8 q9 q40 q42 q44 (@Eq.refl (Scale.R G) q9) (Tropic.X.NF.atom q13 q7) (Tropic.X.NF.atom q13 q8) q43
     have q46 := @fin G κ C (room Ω pos)
     have q47 := @ne G κ C (room Ω pos)
     let q48 := ((ravg fun w => Sub.dim (a.val w)) + ravg fun w => Sub.dim (b.val w)) / dim V
     have q49 := Tropic.X.NF.mul _ q9 _ q48 _ _ _ (Tropic.Op.divRow q13 q9 (dim V)) q45 (Tropic.X.NF.atom q13 q18) q38
     have q50 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q51 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     let q52 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) ε (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     let q53 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q52
     have q54 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q51 q53
     have q55 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q53
     have q57 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q53 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q36) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q36) (@Cash.Proof.z
       (Scale.R G) (Tropic.X.NF.setup q13)) q53 q55 q56
     have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q57 q54
     have q59 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q51 q53)
     have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q58 q50 q59
     let q61 := Tropic.Step.one q13
     have q62 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q63 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q51
     have q64 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q62 q63
     have q65 := Tropic.X.NF.sub _ q61 _ (1 - ε) _ _ _ (Tropic.Op.subRow q13 q61 ε) (Tropic.X.NF.one q13) (Tropic.X.NF.atom q13 ε) q64
     have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (1 - ε) q48) q65 q49 q60
     have q67 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 - ε) q48)) (Tropic.Op.leSub q13 (1 - ε) q48) l
     let q68 := Tropic.Op.mul q13 q14 q18
     have q69 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     have q70 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q69 rfl
     have q71 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q52
     have q72 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q71 rfl
     have q73 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q36
     have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q73 (@Eq.refl Bool true)
     let q75 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q36
     have q76 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q52) q75
     have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q72 q74 q76
     let q78 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q52) q75
     have q79 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q78
     have q80 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q70 q77 q79
     have q81 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q35
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q81 (@Eq.refl Bool true)
     let q83 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q35
     have q84 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Scale.R G)
       (Tropic.X.NF.setup q13))) q78) q83
     have q85 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q80 q82 q84
     have q86 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q68 _ _ _ q66 q67) q85
     let q87 := Tropic.Op.mul q13 (dim V) q18
     have q88 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (dim V) _ _ _ 1 q30
     have q89 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
     have q90 := Tropic.X.NF.mul _ (dim V) _ q87 _ _ _ (@Eq.refl (Scale.R G) q87) (Tropic.X.NF.atom q13 (dim V)) (Tropic.X.NF.atom q13 q18) q89
     have q91 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q92 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) q29
     let q93 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q92
     have q94 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) q93
     have q95 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q91 q94
     have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q87 q61) q90 (Tropic.X.NF.one q13) q95
     have q97 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
     have q98 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q13) q29
     have q99 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) ε _ _ _ 1 q98
     have q100 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (dim V) _ _ _ 1 q99
     have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 (@Eq.refl Bool true)
     let q102 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) ε (nat_lit 1) q29)
     have q103 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q53 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q102)
     have q104 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q97 q101 q103
     have q106 := Tropic.Step.inv_good q13 (dim V) q18 rfl true true
     have q107 := Tropic.Step.inv_good q13 (dim V) q18 rfl false false
     have q110 := fun (q105 : Tropic.Good q13 false false (dim V)) => have q108 := (Iff.mp q106 (Tropic.Step.of_zero _ _ true (Iff.mpr q107 q105)) :); (@Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos q108 :)
     let q111 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q52
     let q112 := Tropic.Op.sub q13 q87 q61
     have q113 := Tropic.Step.of_zero _ (Tropic.Op.mul q13 q112 q111) false (Tropic.X.clearEq _ _ q18 q111 rfl q110)
     have q114 := Tropic.X.D.good _ _ q68 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q96 rfl q104) q113
     have q115 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q102
     have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q115 (@Eq.refl Bool true)
     have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q71 rfl
     let q118 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q102
     let q119 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q52
     have q120 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q118 q119
     have q121 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q116 q117 q120
     let q122 := Tropic.Op.mul q13 q112 q51
     have q123 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q69 rfl
     have q124 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q13) q92
     have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
     have q126 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q93
     have q127 := @Cash.Proof.mulL (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q93 q51 (@Cash.Proof.leaf (Scale.R G)
       (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q93 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps
       (Scale.R G) (Tropic.X.NF.setup q13))) q93) q123 q125 q126
     have q128 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Scale.R G) q122) q96 (@Eq.refl (Scale.R G) q51) q127
     have q129 := Tropic.Step.of_zero _ q122 true (Tropic.X.clearEq _ _ q18 q51 rfl q110)
     have q130 := Tropic.X.D.good q13 true q68 true q122 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Scale.R G)
       (Tropic.X.NF.setup q13))) q93) q128 q129
     have q131 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q69 rfl
     have q132 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q92
     have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q132 (@Eq.refl Bool true)
     let q134 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q92
     have q135 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q134
     have q136 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q131 q133 q135
     have q137 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q118 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
     have q138 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q119 q134
     have q139 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Scale.R G)
       (Tropic.X.NF.setup q13))) q118) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q119 q134)
     have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q137 q138 q139
     have q141 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q114 q121) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q130 q136) q140
     have q142 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q143 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) q118
     have q144 := @Cash.Proof.right0 (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) q118 (@Cash.Proof.leaf (Scale.R G)
       (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q118 q142 q143
     have q145 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q52 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q146 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q75 q134
     let q147 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q75 q134
     have q148 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) q147
     have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q145 q146 q148
     have q150 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q118 q147
     have q151 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q144 q149 q150
     have q152 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q118 q147) q83
     have q153 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q151 q152
     let q154 := Tropic.Op.inv q13 2
     have q155 := Tropic.Op.flipMul q13 (dim V) q154 q3 (Tropic.Op.divRow q13 (dim V) 2)
     have q156 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
     let q157 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
     have q158 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q157
     have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q158 rfl
     let q160 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q157
     have q161 := Tropic.X.NF.scale q13 (dim V) q3 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q157) q160 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q155 q156) (Tropic.X.NF.atom q13 (dim V)) q159
     have q162 := Tropic.Op.flipMul q13 q4 q154 q5 (Tropic.Op.divRow q13 q4 2)
     have q163 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q13) q52
     have q164 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) (dim V) _ _ _ 1 q163
     have q165 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q164 rfl
     let q166 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) q52
     let q167 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q166
     have q168 := Tropic.X.NF.mul q13 ε (dim V) q4 q111 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q157) q167 rfl (Tropic.X.NF.atom q13 ε) (Tropic.X.NF.atom q13 (dim V)) q165
     have q169 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q166
     have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q169 rfl
     have q171 := Tropic.X.NF.scale q13 q4 q5 q167 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q166) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q162 q156) q168 q170
     have q172 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q166 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q173 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) q160
     have q174 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q172 q173
     have q175 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q3 q5) q161 q171 q174
     have q176 := Tropic.Op.flipMul q13 q9 q154 q10 (Tropic.Op.divRow q13 q9 2)
     have q177 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q39
     have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q177 (@Eq.refl Bool true)
     have q179 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q41
     have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q179 (@Eq.refl Bool true)
     let q181 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q39
     let q182 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q41
     have q183 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q181 q182
     have q184 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q178 q180 q183
     have q185 := Tropic.X.NF.scale q13 q9 q10 q44 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q181 q182) 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q176 q156) q45 q184
     have q186 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q39 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q187 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q41 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q188 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q160
     have q189 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q160 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q41) q182 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q160 q187 q188
     let q190 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q166
     have q191 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q190 q160
     have q192 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q189 q191
     have q193 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q190 q160)
     have q194 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q186 q192 q193
     have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q6 q10) q175 q185 q194
     have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q31 rfl
     have q197 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) ε _ _ _ 1 q30
     have q198 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (dim V) _ _ _ 1 q197
     have q199 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q198 (@Eq.refl Bool true)
     have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q88 rfl
     have q201 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q33 rfl
     let q202 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q92
     let q203 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q36
     have q204 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q202 q203
     have q205 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q200 q201 q204
     let q206 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q102
     let q207 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q203 q202
     have q208 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q206 q207
     have q209 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q199 q205 q208
     have q210 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q35) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q206 q207)
     have q211 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q196 q209 q210
     have q212 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q195 (Tropic.X.NF.atom q13 q18) q211
     have q213 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q102 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q214 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q36 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q215 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q92 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q216 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13))
     have q217 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) q75 q134 q203 q202 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q13)) q214 q215 q216
     have q218 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) q118 q147 q206 q207 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G)
       (Tropic.X.NF.setup q13)) q213 q217 q216
     have q219 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q35 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q220 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q118 q147) q83 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q206 q207) (@Cash.Proof.leaf (Scale.R G)
       (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q35) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q218 q219 q216
     have q221 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q86 q141 q153) q212 q220
     have q223 := fun (q1 : ¬q6 ≤ q10) => have q16 := (fun (q11 : Tropic.Good q13 false false q14) => have q15 := (@Iff.mpr _ (Tropic.Good q13 true true q14) (Tropic.Op.leSub q13 q6 q10) (Tropic.Step.of_zero _ _ true q11) :); (q1 q15 :) :);
       have q24 := (fun (q22 : ¬Tropic.Good q13 true false q14) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q13 q6 q10) (@Tropic.Step.sign_cover q13 q14 q22)) :); have q28 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q24)
       (Classical.byContradiction q27) :); (Tropic.Step.prod_nz _ _ _ _ rfl q16 q21 (Tropic.Step.sign_zero _ _ q28 q221) :)
     exact Classical.byContradiction q223)
  intro Z
  have u := h.high Z
  dsimp only [Cut.dim,mean,_root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bit_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.cut_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Room.fixed_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.eval_mk, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.lo_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.scale_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.see_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.zero_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.const_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.top_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.hi_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.bot_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.inf_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Cut.sup_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.up_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.add_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Tray.down_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.pull_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.bend_val, _root_.OAI.NumberTheory.RankCircuits.XTR.Lab.Ray.shift_val] at u
  rw [room_mass,ravg_const,← add_div] at u
  rw [@ravg_add]; swap; · exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J)
    (legal_auto a J)) a_1)) (legal_auto Z J))
  swap; · exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b J)) a))
    (legal_auto Z J))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := ravg fun x => Sub.dim (a.val x ⊓ Z)
   let q3 := ravg fun x => Sub.dim (b.val x ⊓ Z)
   let q4 := q2 + q3
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q6 := q4 / 2
   let q7 := Sub.dim Z / 2
   let q8 := ε * dim V
   let q9 := q8 / 2
   let q10 := q7 + q9
   have q12 := @Scale.instIsStrictOrderedRingR G
   let q13 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q12 }
   let q14 := Tropic.Op.sub q13 q6 q10
   let q18 := Tropic.Op.inv q13 (dim V)
   have q19 := Tropic.Op.ltNot q13 (Tropic.Step.zero q13) (dim V)
   have q21 := fun (q17 : Tropic.Good q13 false false q18) => @Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos (@Iff.mp _ _ (@Tropic.Step.inv_good q13 _ q18 rfl _ _) (@Tropic.Step.of_zero q13 q18 _ q17))
   have q27 := fun (q25 : ¬Tropic.Good q13 true false q18) => @Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos (@Iff.mp _ _ (@Tropic.Step.inv_good q13 _ q18 rfl _ _) (@Tropic.Step.sign_cover q13 q18 q25))
   let q29 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q18 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
   have q30 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q29
   have q31 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q3 _ _ _ 1 q30
   have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   have q33 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q2 _ _ _ 1 q30
   have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
   let q35 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q3 (nat_lit 1) q29
   let q36 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q35
   let q37 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q2 (nat_lit 1) q29
   let q38 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q37
   have q39 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q36 q38
   have q40 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q32 q34 q39
   let q41 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q2 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
   let q42 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q41
   let q43 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
   let q44 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q43
   have q45 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q42 q44
   let q46 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q44 q42
   have q47 := Tropic.X.NF.add q13 q2 q3 q4 q42 q44 q46 (@Eq.refl (Scale.R G) q4) (Tropic.X.NF.atom q13 q2) (Tropic.X.NF.atom q13 q3) q45
   have q48 := @fin G κ C (room Ω pos)
   have q49 := @ne G κ C (room Ω pos)
   let q50 := ((ravg fun w => Sub.dim (a.val w ⊓ Z)) + ravg fun w => Sub.dim (b.val w ⊓ Z)) / dim V
   have q51 := Tropic.X.NF.mul _ q4 _ q50 _ _ _ (Tropic.Op.divRow q13 q4 (dim V)) q47 (Tropic.X.NF.atom q13 q18) q40
   let q52 := Sub.dim Z / dim V + ε
   have q53 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (Sub.dim Z) _ _ _ 1 q30
   have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
   have q55 := Tropic.X.NF.mul _ (Sub.dim Z) _ (Sub.dim Z / dim V) _ _ _ (Tropic.Op.divRow q13 (Sub.dim Z) (dim V)) (Tropic.X.NF.atom q13 (Sub.dim Z)) (Tropic.X.NF.atom q13 q18) q54
   let q56 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (Sub.dim Z) (nat_lit 1) q29
   let q57 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q56
   let q58 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) ε (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
   let q59 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q58
   have q60 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q57 q59
   have q61 := Tropic.X.NF.add q13 (Sub.dim Z / dim V) ε q52 q57 q59 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q57 q59) (@Eq.refl (Scale.R G) q52) q55 (Tropic.X.NF.atom q13 ε) q60
   have q62 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q38
   have q64 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q38 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q58) q59 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q38 q62 q63
   have q65 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q36
   have q67 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q36 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q56) q57 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q36 q65 q66
   have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q67 q64 q39
   have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q50 q52) q51 q61 q68
   have q70 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q50 q52)) (Tropic.Op.leSub q13 q50 q52) u
   let q71 := Tropic.Op.mul q13 q14 q18
   have q72 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q35
   have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q72 (@Eq.refl Bool true)
   have q74 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q56
   have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q74 (@Eq.refl Bool true)
   let q76 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q35
   let q77 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q56
   have q78 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q76 q77
   have q79 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q73 q75 q78
   have q80 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q37
   have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q80 (@Eq.refl Bool true)
   have q82 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q58
   have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q82 rfl
   let q84 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q37
   have q85 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q84 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q58)
   have q86 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q81 q83 q85
   have q87 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q76 q77) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q84 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13)
     (⟨1, 0, 1⟩) q58))
   have q88 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q79 q86 q87
   have q89 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q71 _ _ _ q69 q70) q88
   let q90 := Tropic.Op.mul q13 (dim V) q18
   let q91 := Tropic.Step.one q13
   have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (dim V) _ _ _ 1 q30
   have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := Tropic.X.NF.mul _ (dim V) _ q90 _ _ _ (@Eq.refl (Scale.R G) q90) (Tropic.X.NF.atom q13 (dim V)) (Tropic.X.NF.atom q13 q18) q93
   have q95 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q96 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) q29
   have q97 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q96)
   have q98 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q95 q97
   have q99 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q90 q91) q94 (Tropic.X.NF.one q13) q98
   have q100 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q82 rfl
   have q101 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q13) q96
   have q102 := @Cash.Proof.preR (Scale.R G) (Tropic.X.NF.setup q13) ε q96 (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)) q96 1 q101
   have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 (@Eq.refl Bool true)
   let q104 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) ε (nat_lit 1) q96
   have q105 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q58) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q104)
   have q106 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q100 q103 q105
   have q108 := Tropic.Step.inv_good q13 (dim V) q18 rfl true true
   have q109 := Tropic.Step.inv_good q13 (dim V) q18 rfl false false
   have q112 := fun (q107 : Tropic.Good q13 false false (dim V)) => have q110 := (Iff.mp q108 (Tropic.Step.of_zero _ _ true (Iff.mpr q109 q107)) :); (@Iff.mp (0 < dim V) (¬Tropic.Good q13 true true (dim V)) q19 pos q110 :)
   have q113 := Tropic.Step.of_zero _ (Tropic.Op.mul q13 (Tropic.Op.sub q13 q90 q91) q59) false (Tropic.X.clearEq _ _ q18 q59 rfl q112)
   have q114 := Tropic.X.D.good _ _ q71 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q99 rfl q106) q113
   have q115 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q104
   have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q115 (@Eq.refl Bool true)
   have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q82 rfl
   let q118 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q104
   have q119 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q118 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q58)
   have q120 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q116 q117 q119
   have q121 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q58 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q122 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q84
   have q123 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q84 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q58) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q58) (@Cash.Proof.z
     (Scale.R G) (Tropic.X.NF.setup q13)) q84 q121 q122
   have q124 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q76 q118
   let q125 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q118 q76
   have q126 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q125 q77
   have q127 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q124 q126
   have q128 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q125 q77) q84
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q127 q123 q128
   have q130 := Tropic.X.D.plus _ _ _ _ _ _ q89 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q114 q120) q129
   let q131 := Tropic.Op.inv q13 2
   have q132 := Tropic.Op.flipMul q13 q4 q131 q6 (Tropic.Op.divRow q13 q4 2)
   have q133 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
   have q134 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q43
   have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q134 rfl
   have q136 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q41
   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q136 rfl
   let q138 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q43
   let q139 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q41
   have q140 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q138 q139
   have q141 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q135 q137 q140
   have q142 := Tropic.X.NF.scale q13 q4 q6 q46 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q138 q139) 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q132 q133) q47 q141
   have q143 := Tropic.Op.flipMul q13 (Sub.dim Z) q131 q7 (Tropic.Op.divRow q13 (Sub.dim Z) 2)
   let q144 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (Sub.dim Z) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13))
   have q145 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q144
   have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q145 rfl
   let q147 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q144
   have q148 := Tropic.X.NF.scale q13 (Sub.dim Z) q7 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q144) q147 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q143 q133) (Tropic.X.NF.atom q13 (Sub.dim Z)) q146
   have q149 := Tropic.Op.flipMul q13 q8 q131 q9 (Tropic.Op.divRow q13 q8 2)
   have q150 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   have q151 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) ε _ _ _ 1 q150
   have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
   let q153 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) ε (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q154 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q153
   have q155 := Tropic.X.NF.mul q13 ε (dim V) q8 q59 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) (dim V) (nat_lit 1) (@Cash.Proof.eps (Scale.R G)
     (Tropic.X.NF.setup q13)))) q154 rfl (Tropic.X.NF.atom q13 ε) (Tropic.X.NF.atom q13 (dim V)) q152
   have q156 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) q153
   have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q156 rfl
   let q158 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q153
   have q159 := Tropic.X.NF.scale q13 q8 q9 q154 q158 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q149 q133) q155 q157
   have q160 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q147 q158
   have q161 := Tropic.X.NF.add q13 q7 q9 q10 q147 q158 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q147 q158) rfl q148 q159 q160
   have q162 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q144 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q163 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) q138
   have q164 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q153 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q165 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q138
   have q166 := @Cash.Proof.left1 (Scale.R G) (Tropic.X.NF.setup q13) q138 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q153) q158 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q138 q164 q165
   have q167 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q162 q166 q163
   have q168 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q167 q140
   have q169 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q6 q10) q142 q161 q168
   have q170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q53 rfl
   have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q31 rfl
   have q172 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) ε _ _ _ 1 q92
   have q173 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q172 (@Eq.refl Bool true)
   let q174 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q35
   let q175 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q104
   have q176 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q174 q175
   have q177 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q171 q173 q176
   let q178 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 1⟩) q56
   let q179 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q175 q174
   have q180 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q178 q179
   have q181 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q170 q177 q180
   have q182 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q33 rfl
   have q183 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q179 q178) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q37)
   have q184 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q181 q182 q183
   have q185 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q169 (Tropic.X.NF.atom q13 q18) q184
   have q186 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q104 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q187 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q35 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q188 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13))
   have q189 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) q118 q76 q175 q174 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q13)) q186 q187 q188
   have q190 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q56 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q191 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) q125 q77 q179 q178 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G)
     (Tropic.X.NF.setup q13)) q189 q190 q188
   have q192 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q37 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q193 := @Cash.Proof.both (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q125 q77) q84 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q179 q178) (@Cash.Proof.leaf (Scale.R G)
     (Tropic.X.NF.setup q13) (⟨1, 0, 1⟩) q37) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q191 q192 q188
   have q195 := fun (q1 : ¬q6 ≤ q10) => have q16 := (fun (q11 : Tropic.Good q13 false false q14) => have q15 := (@Iff.mpr _ (Tropic.Good q13 true true q14) (Tropic.Op.leSub q13 q6 q10) (Tropic.Step.of_zero _ _ true q11) :); (q1 q15 :) :);
     have q24 := (fun (q22 : ¬Tropic.Good q13 true false q14) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q13 q6 q10) (@Tropic.Step.sign_cover q13 q14 q22)) :); have q28 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q24)
     (Classical.byContradiction q27) :); have q194 := (Tropic.Step.sign_zero _ _ q28 (Tropic.X.D.doneNeg _ _ _ _ _ q130 q185 q193) :); (Tropic.Step.prod_nz _ _ _ _ rfl q16 q21 q194 :)
   exact Classical.byContradiction q195)

theorem Half.mono (h : Half a b ε) {δ} (e : ε ≤ δ) : Half a b δ :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q2 := @Scale.instIsStrictOrderedRingR G
       let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
       let q4 := Tropic.Op.sub q3 (1 - δ) (Cut.dim a + Cut.dim b)
       have q5 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5 (Tropic.fork q3 4
         (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) 0 (1 - δ) 19 rfl rfl
       have q6 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5 (Tropic.fork q3 4
         (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) 1 δ 19 rfl rfl
       have q7 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5 (Tropic.fork q3 4
         (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) 2 (Tropic.Step.one q3) 19 rfl rfl
       have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Tropic.Step.one q3) δ)
       have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 19 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 19 rfl rfl) _ _ q5 (@Tropic.Op.subRow q3 _ _))
       have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
       have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 19 rfl rfl) ε _ (@Tropic.spot_intro q3 _ 6 ε 19 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ ε)) _ (@Tropic.Lin.rzPlus q3 _ _
         (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _)) _ (@Tropic.Lin.radd q3 _ _ _
         (@Tropic.spot_intro q3 _ 8 _ 19 rfl rfl) δ _ q6 ε _ (@Tropic.spot_intro q3 _ 6 ε 19 rfl rfl) (@Tropic.Op.subRow q3 ε δ)))
       have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
       have q13 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5
         (Tropic.fork q3 4 (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) 7 (Tropic.Op.sub q3
         (1 - ε) (Cut.dim a + Cut.dim b)) 19 rfl rfl
       have q14 := Tropic.Op.leSub q3 (1 - ε) (Cut.dim a + Cut.dim b)
       have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b))) q14 (@low _ _ _ _ qi1 qi2 qi3 _ pos _ _ _ h)
       have q16 := Tropic.spot_intro q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5
         (Tropic.fork q3 4 (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) 8
         (Tropic.Op.sub q3 ε δ) 19 rfl rfl
       have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 ε δ)) (Tropic.Op.leSub q3 ε δ) e
       have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17)
       have q22 := fun (q1 : ¬1 - δ ≤ Cut.dim a + Cut.dim b) => have q20 := (fun (q19 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q19) :);
         (Tropic.Lin.finish q3 ({ base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 1 - δ) fun h => δ) (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) fun h => q4)) (Tropic.fork q3 5 (Tropic.fork q3 4
            (fun h => Cut.dim a + Cut.dim b) fun h => 1 - ε) (Tropic.fork q3 6 (fun h => ε) (Tropic.fork q3 7 (fun h => Tropic.Op.sub q3 (1 - ε) (Cut.dim a + Cut.dim b)) fun h => Tropic.Op.sub q3 ε δ))) }) true q4 true (Tropic.Pack.spot
            (Nat.pow 19 3)) (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot
            (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
            (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q18) 0 (@Tropic.checked q3 _ _ 19 rfl rfl) q20 :)
       exact Classical.byContradiction q22),fun z => (h.high z).trans (add_le_add le_rfl e)⟩

theorem half_compl (h : IsCompl (wall p a) (wall p b)) :
    ∃ ε, ε ≺ₐ[p] 1 ∧ Half a b ε := by
  have x := h.inf_eq_bot; have y := h.sup_eq_top
  rw [← wall_inf,wall_eq_bot] at x
  rw [← wall_sup,wall_eq_top] at y
  refine ⟨(a ⊓ b).dim + (1 - (a ⊔ b).dim),by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 qi3
                                              let q2 := Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))
                                              have q4 := @Scale.instIsStrictOrderedRingR G
                                              let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                              let q6 := Tropic.Step.two q5
                                              have q7 := Tropic.Op.subRow q5 (Tropic.Step.one q5) (Cut.dim (a ⊔ b))
                                              have q8 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h =>
                                                                                   q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6 (fun h =>
                                                Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 3 (1 - Cut.dim (a ⊔ b)) 17 rfl rfl
                                              have q9 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h =>
                                                                                   q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6 (fun h =>
                                                Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 4 (Cut.dim (a ⊔ b)) 17 rfl rfl
                                              have q10 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2
                                                                                    (fun h => q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6
                                                (fun h => Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 1 (Tropic.Step.one q5) 17 rfl rfl
                                              have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q7)
                                              have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) rfl
                                              have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 17 rfl rfl)
                                                (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 17 rfl rfl) _ _ q10 _ _ q9 (@Tropic.Op.subRow q5 _ _)))
                                              have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ q13
                                              have q15 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2
                                                                                    (fun h => q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6
                                                (fun h => Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 7 (Tropic.Step.zero q5) 17 rfl rfl
                                              have q16 := Tropic.Lin.ofGood _ _ false q2 true _ _ q15 (@Eq.refl (Scale.R G) (Tropic.Step.zero q5))
                                              have q17 := Tropic.Lin.ofZero _ _ false q2 _ q14
                                              have q18 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q16
                                              have q22 := @Iff.mp _ (¬Tropic.Cmp q5 p (Tropic.Step.one q5) (Cut.dim (a ⊔ b) - 1)) (@Iff.refl _) y
                                              have q26 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2
                                                                                    (fun h => q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6
                                                (fun h => Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 6 (Cut.dim (a ⊓ b) - 0) 17 rfl rfl
                                              have q27 := Tropic.spot_intro q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2
                                                                                    (fun h => q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6
                                                (fun h => Cut.dim (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) 0 (Cut.dim (a ⊔ b) - 1) 17 rfl rfl
                                              have q33 := Tropic.checked q5 ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h =>
                                                                                 q2) fun h => 1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6 (fun h => Cut.dim
                                                (a ⊓ b) - 0) fun h => Tropic.Step.zero q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                              have q35 := fun (q1 : ¬Much p q2 1) => have q21 := (fun (q20 : ¬Tropic.Cmp q5 p (Tropic.Step.one q5) q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q25 := (fun (q19 : Tropic.Cmp q5 q6 q2 (Cut.dim (a ⊓ b) - 0)) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) _ _ q10 (@Iff.mp _ _ (@Iff.refl _) x) (Tropic.Step.cmp_link _ _ _ _ q19 q23) _ (@Tropic.Mag.plus q5 _ p _ (@Tropic.Mag.weak q5 _ p p _ _ q10 q2 _
                                                (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q5 p)) _ (@Tropic.Mag.weak q5 _ p q6 q2 _
                                                (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 17 rfl rfl) q19 q23 (@Tropic.Mag.twoMark q5 p))) (@Tropic.checked q5 _ _ 17 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ q24 :) :); have q30 := (fun (q3 : ¬Tropic.Cmp q5 q6 q2 (Cut.dim (a ⊔ b) - 1)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 17 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q26 q25) (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q3) :); (Tropic.Lin.finish q5
                                                ({ base := 17, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊔ b) - 1) fun h => Tropic.Step.one q5) (Tropic.fork q5 2 (fun h => q2) fun h => 1 - Cut.dim
                                                     (a ⊔ b))) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊓ b)) (Tropic.fork q5 6 (fun h => Cut.dim (a ⊓ b) - 0) fun h =>
                                                Tropic.Step.zero q5)) }) false q2 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q28) 0
                                                (@Tropic.checked q5 _ _ 17 rfl rfl) q23 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q23 :); have q32 := (Tropic.Mag.plus _ _ _ _
                                                (@Tropic.Mag.weak q5 _ p p _ _ q10 q2 _ (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q5 p)) _
                                                (@Tropic.Mag.weak q5 _ p q6 q2 _ (@Tropic.spot_intro q5 _ 2 q2 17 rfl rfl) _ _ q27 (Classical.byContradiction q30) q23 (@Tropic.Mag.twoMark q5 p)) :);
                                                have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q10 q22 q31 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                              exact Classical.byContradiction q35), ⟨by (set_option backward.isDefEq.respectTransparency false in
                                                                                         rename_i qi1 qi2 qi3
                                                                                         let q2 := 1 - (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b)))
                                                                                         have q3 := @Scale.instIsStrictOrderedRingR G
                                                                                         let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                                                         let q5 := Tropic.Op.sub q4 q2 (Cut.dim a + Cut.dim b)
                                                                                         have q6 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 - Cut.dim (a ⊔ b)) fun h =>
                                                                                                                              Cut.dim (a ⊔ b)) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) (Tropic.fork q4 3 (fun h => Cut.dim (a ⊓ b))
                                                                                                                              fun h => Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => q5)
                                                                                           (Tropic.fork q4 7 (fun h => Cut.dim a + Cut.dim b) (Tropic.fork q4 8 (fun h => Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) fun h => Tropic.Op.sub q4 (Cut.dim
                                                                                           (a ⊓ b) + Cut.dim (a ⊔ b)) (Cut.dim a + Cut.dim b)))) }) 3 (Cut.dim (a ⊓ b)) 23 rfl rfl
                                                                                         have q7 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 - Cut.dim (a ⊔ b)) fun h =>
                                                                                                                              Cut.dim (a ⊔ b)) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) (Tropic.fork q4 3 (fun h => Cut.dim (a ⊓ b))
                                                                                                                              fun h => Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => q5)
                                                                                           (Tropic.fork q4 7 (fun h => Cut.dim a + Cut.dim b) (Tropic.fork q4 8 (fun h => Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) fun h => Tropic.Op.sub q4 (Cut.dim
                                                                                           (a ⊓ b) + Cut.dim (a ⊔ b)) (Cut.dim a + Cut.dim b)))) }) 0 (1 - Cut.dim (a ⊔ b)) 23 rfl rfl
                                                                                         have q8 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 - Cut.dim (a ⊔ b)) fun h =>
                                                                                                                              Cut.dim (a ⊔ b)) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) (Tropic.fork q4 3 (fun h => Cut.dim (a ⊓ b))
                                                                                                                              fun h => Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => q5)
                                                                                           (Tropic.fork q4 7 (fun h => Cut.dim a + Cut.dim b) (Tropic.fork q4 8 (fun h => Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) fun h => Tropic.Op.sub q4 (Cut.dim
                                                                                           (a ⊓ b) + Cut.dim (a ⊔ b)) (Cut.dim a + Cut.dim b)))) }) 4 (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) 23 rfl rfl
                                                                                         have q9 := @Eq.refl (Scale.R G) (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b)))
                                                                                         have q10 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q9)
                                                                                         have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ q2 _ (@Tropic.spot_intro q4 _ 5 q2 23 rfl rfl) _ _ q8 _ _
                                                                                           (@Tropic.spot_intro q4 _ 2 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                                                         have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _
                                                                                           (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                                         have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ q6 _ _ (@Tropic.spot_intro q4 _ 1 _ 23 rfl rfl) _ _
                                                                                           (@Tropic.spot_intro q4 _ 8 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 23 rfl rfl) _ _
                                                                                           (@Tropic.spot_intro q4 _ 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                                                                                         have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 6 q5 23 rfl rfl) _ _
                                                                                           (@Tropic.spot_intro q4 _ 7 _ 23 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 5 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q13
                                                                                         have q15 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q14)
                                                                                         have q16 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 - Cut.dim (a ⊔ b)) fun h =>
                                                                                                                               Cut.dim (a ⊔ b)) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) (Tropic.fork q4 3 (fun h => Cut.dim (a ⊓ b))
                                                                                                                               fun h => Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h =>
                                                                                           q5) (Tropic.fork q4 7 (fun h => Cut.dim a + Cut.dim b) (Tropic.fork q4 8 (fun h => Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) fun h => Tropic.Op.sub q4
                                                                                           (Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) (Cut.dim a + Cut.dim b)))) }) 9 (Tropic.Op.sub q4 (Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b))
                                                                                           (Cut.dim a + Cut.dim b)) 23 rfl rfl
                                                                                         have q17 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) (@Cut.valuation G κ C _ a b))
                                                                                         have q18 := Tropic.Lin.ofGood _ _ true q5 false _ _ q6 (@Cut.dim_nonneg G κ C (room Ω pos) (a ⊓ b))
                                                                                         have q19 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q18 2
                                                                                         have q20 := Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 q17)
                                                                                         have q24 := fun (q1 : ¬q2 ≤ Cut.dim a + Cut.dim b) => have q22 := (fun (q21 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _
                                                                                           (@Tropic.Op.leSub q4 q2 _) q21) :);
                                                                                           (Tropic.Lin.finish q4 ({ base := 23, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim
                                                                                                                      (a ⊔ b)) (Tropic.fork q4 2 (fun h => Tropic.Step.one q4) (Tropic.fork q4 3 (fun h => Cut.dim (a ⊓ b)) fun h => Cut.dim
                                                                                                                      (a ⊓ b) + (1 - Cut.dim (a ⊔ b))))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => q2) fun h => q5) (Tropic.fork q4 7
                                                                                              (fun h => Cut.dim a + Cut.dim b) (Tropic.fork q4 8 (fun h => Cut.dim (a ⊓ b) + Cut.dim (a ⊔ b)) fun h => Tropic.Op.sub q4 (Cut.dim
                                                                                              (a ⊓ b) + Cut.dim (a ⊔ b)) (Cut.dim a + Cut.dim b)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl)
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                                              (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                              (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                                              (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 _ _ 23 rfl rfl) q22 :)
                                                                                         exact Classical.byContradiction q24),fun z => ?_⟩⟩
  intro u
  rw [← Cut.valuation]
  have k := Cut.dim_mono (show (a ⊓ u) ⊓ (b ⊓ u) ≤ a ⊓ b from inf_le_inf inf_le_left inf_le_left)
  have m := Cut.dim_mono (show (a ⊓ u) ⊔ (b ⊓ u) ≤ u from sup_le inf_le_right inf_le_right)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Cut.dim (a ⊓ u ⊓ (b ⊓ u)) + Cut.dim (a ⊓ u ⊔ b ⊓ u)
   let q3 := Cut.dim u + (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b)))
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Op.sub q5 q2 q3
   have q7 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                        (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 6 (Cut.dim (a ⊓ b)) 29 rfl rfl
   have q8 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                        (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 3 (1 - Cut.dim (a ⊔ b)) 29 rfl rfl
   have q9 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                        (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 7 (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) 29 rfl rfl
   have q10 := @Eq.refl (Scale.R G) (Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b)))
   have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q10)
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 29 rfl rfl) _ _ q9 q3 _ (@Tropic.spot_intro q5 _ 9 q3 29 rfl rfl) rfl)
   have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 2 q2 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 _ _ _ q8 _ _
     (@Tropic.spot_intro q5 _ 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12)
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 10 q6 29 rfl rfl) q3 _ (@Tropic.spot_intro q5 _ 9 q3 29 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 2 q2 29 rfl rfl)
     (@Tropic.Op.subRow q5 q2 q3))) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 29 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q5 _ 0 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 8 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 _ 29 rfl rfl)
     (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 29 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q17 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
   have q18 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                         (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 11 (Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b))) 29 rfl rfl
   have q19 := Tropic.Op.leSub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b))
   have q20 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))) q19 k
   have q21 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q20)
   have q22 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                         (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 12 (Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) 29 rfl rfl
   have q23 := Tropic.Op.leSub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)
   have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u))) q23 m
   have q25 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                         (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
     Cut.dim (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b)))
     (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) 13 (Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)) 29 rfl rfl
   have q26 := Tropic.Op.leSub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)
   have q27 := @Iff.mp (Cut.dim (a ⊔ b) ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5))) q26 (@Cut.unit G κ C (room Ω pos) (a ⊔ b))
   have q28 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q25 q27)
   have q33 := fun (q1 : ¬q2 ≤ q3) => have q31 := (fun (q29 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3) q29) :);
     (Tropic.Lin.finish q5 ({ base := 29, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Tropic.fork q5 1 (fun h => Cut.dim (a ⊓ u ⊔ b ⊓ u)) fun h => q2)) (Tropic.fork q5 4
                                (Tropic.fork q5 3 (fun h => 1 - Cut.dim (a ⊔ b)) fun h => Cut.dim (a ⊔ b)) (Tropic.fork q5 5 (fun h => Tropic.Step.one q5) fun h => Cut.dim (a ⊓ b)))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Cut.dim
        (a ⊓ b) + (1 - Cut.dim (a ⊔ b))) (Tropic.fork q5 8 (fun h => Cut.dim u) fun h => q3)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q6) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊓ (b ⊓ u))) (Cut.dim (a ⊓ b))) (Tropic.fork q5 12
        (fun h => Tropic.Op.sub q5 (Cut.dim (a ⊓ u ⊔ b ⊓ u)) (Cut.dim u)) fun h => Tropic.Op.sub q5 (Cut.dim (a ⊔ b)) (Tropic.Step.one q5)))) }) true q6 true (Tropic.Pack.spot (Nat.pow 29 10)) (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl)
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
        (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10))
        (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q28) 0 (@Tropic.checked q5 _ _ 29 rfl rfl) q31 :)
   exact Classical.byContradiction q33)

end Room

variable {p : G.R}

/-- Ability to pad the sector so both mixed endpoint
distributions are semistable of density 1/2 up to a sufficiently
small error, relative to share. -/
def Tray.Packed (s : Tray (room Ω pos)) (p : G.R) :=
  ∃ (a b : (room Ω pos).Cut) (ε : G.R), ε ≺ₐ[p] s.share ∧ a ≤ b ∧
    Room.Half s.hi a ε ∧ Room.Half s.lo b ε

theorem Tray.Packed.project {s : Tray (room Ω pos)} (h : s.Packed p) (t : Tilt G)
    [Testable (t.Hand Ω)] [Testable (t.Key Ω)] [Testable (t.Hand (Draw Ω))] [Testable t.Mat]
    (big : t.B⁻¹ ≺ₐ[p] s.share) : Nonempty (Projector p s t) := by
  obtain ⟨a,b,ε,k,e,x,y⟩ := h
  let pad (w) : V.Sector := ⟨a w,b w,e w⟩
  obtain ⟨c⟩ := codec (t := t) (P := pad) (by unfold pad; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_mk J) (legal_auto V J)) (Plot.app (Plot.app (Cut.legal_val J) (legal_auto a J)) a_1))
                                                (Plot.app (Plot.app (Cut.legal_val J) (legal_auto b J)) a_1)) (plot_proof fun i => e (x i))) s.legal _ x.stable y.stable
  refine ⟨⟨_,c,?_⟩⟩
  unfold share at k big; rw [room_mass] at k big
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 _ _ _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q4 := 8 * Tilt.B t
   let q5 := q4 * dim V
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q7 := 10 * Tilt.M t
   let q8 := ε * dim V
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := q8 / 2
   let q11 := q7 * q10
   let q12 := q5 + q11
   let q13 := 4 * q12
   let q14 := mass (lab s)
   let q15 := Tilt.M t * q14
   have q17 := @Scale.instIsStrictOrderedRingR G
   let q18 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q17 }
   let q20 := Tropic.Step.two q18
   let q26 := Tropic.Step.zero q18
   let q27 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.M t) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))
   let q28 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q27
   have q30 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))
   have q32 := @Cash.Proof.preB _ (Tropic.X.NF.setup q18) (Tilt.B t) _ _ _ 1 1 q31
   have q33 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q34 := Tilt.B t * Tilt.B t
   let q35 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.B t) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))
   let q36 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q35
   let q37 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.B t) (nat_lit 2) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))
   have q38 := Tropic.X.NF.mul q18 (Tilt.B t) (Tilt.B t) q34 q36 q36 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q37) rfl (Tropic.X.NF.atom q18 (Tilt.B t)) (Tropic.X.NF.atom q18 (Tilt.B t)) q33
   have q39 := Tropic.X.D.good q18 true (Tilt.B t) false q34 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q37) q38 (Tropic.Step.square q18 (Tilt.B t) q34 rfl)
   have q40 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q18) q36 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q37)
   have q41 := Tropic.X.NF.add q18 (Tilt.B t) q34 (Tilt.B t + q34) q36 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q37) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (Scale.R G)
     (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q37) q36) rfl (Tropic.X.NF.atom q18 (Tilt.B t)) q38 q40
   have q42 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q18) q28
   have q44 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q42 q43
   have q45 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ _ q44 q45 q43
   have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q18 (Tilt.M t) (Tilt.B t + q34)) (Tropic.X.NF.atom q18 (Tilt.M t)) q41 q46
   have q48 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q18 _ _) (@Tilt.MB G t))
   have q49 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q49 q43
   have q51 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q18) q28 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q35)
   have q52 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q50 q51
   have q53 := Tropic.X.D.good q18 true (Tilt.B t) false (Tropic.Op.sub q18 (Tilt.M t) (Tilt.B t + q34)) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q18) q28 (@Cash.Proof.leaf
     (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q37)) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q35)) q47 q48
   have q54 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q55 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q35)
   have q56 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q54 q55
   have q60 := fun (q25 : ¬Tropic.Promo q18 true (Tilt.B t) (Tilt.M t)) => have q29 := (Tropic.X.D.lack q18 (Tilt.B t) true (Tilt.M t) q28 (Tropic.X.NF.atom q18 (Tilt.M t)) q25 :); have q57 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q29 q30) (Tropic.X.D.plus _ _ _ _ _ _ q39 q53 q52) q56 :); have q58 := (Tropic.X.D.doneNeg _ _ _ _ _ q57 (Tropic.X.NF.atom q18 (Tilt.B t)) q45 :);
     (@Iff.mp (0 < Tilt.B t) (¬Tropic.Good q18 true true (Tilt.B t)) (Tropic.Op.ltNot q18 q26 (Tilt.B t)) (@Tilt.B_pos G t) q58 :)
   have q61 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60)
   let q63 := (Tilt.B t)⁻¹
   have q64 := Tropic.Step.inv_good q18 (Tilt.B t) q63 rfl true true
   have q65 := Tropic.Step.inv_good q18 (Tilt.B t) q63 rfl false false
   have q68 := fun (q62 : Tropic.Good q18 false false (Tilt.B t)) => have q66 := (Tropic.Step.of_zero q18 q63 true (Iff.mpr q65 q62) :);
     (@Iff.mp (0 < Tilt.B t) (¬Tropic.Good q18 true true (Tilt.B t)) (Tropic.Op.ltNot q18 q26 (Tilt.B t)) (@Tilt.B_pos G t) (Iff.mp q64 q66) :)
   have q71 := fun (q69 : Tropic.Good q18 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q18 true true q14) (Tropic.Op.ltNot q18 q26 q14) (@mass_pos G κ C (lab s)) (Tropic.Step.of_zero q18 q14 true q69)
   have q72 := Tropic.Step.prod_nz q18 (Tilt.M t) q14 q15 rfl (Tropic.Step.cmp_link _ q20 _ _ q61 q68) q71
   have q73 := Tropic.Op.scaleMul q18 8 (Tilt.B t) q4 1 8 rfl (Tropic.Op.castRow q18 8)
   have q74 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) q35
   have q75 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q74 rfl
   let q76 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨8, 0, 0⟩) q35
   have q77 := Tropic.X.NF.scale q18 (Tilt.B t) q4 q36 q76 0 8 7 0 rfl q73 (Tropic.X.NF.atom q18 (Tilt.B t)) q75
   let q78 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (dim V) (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))
   have q79 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) q78
   have q80 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (Tilt.B t) _ _ _ 1 q79
   have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q80 rfl
   let q82 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨8, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.B t) (nat_lit 1) q78)
   have q83 := Tropic.X.NF.mul q18 q4 (dim V) q5 q76 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q78) q82 rfl q77 (Tropic.X.NF.atom q18 (dim V)) q81
   have q84 := Tropic.Op.scaleMul q18 10 (Tilt.M t) q7 1 10 rfl (Tropic.Op.castRow q18 10)
   have q85 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) q27
   have q86 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) q85 rfl
   let q87 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨10, 0, 0⟩) q27
   have q88 := Tropic.X.NF.scale q18 (Tilt.M t) q7 q28 q87 0 10 9 0 rfl q84 (Tropic.X.NF.atom q18 (Tilt.M t)) q86
   have q89 := Tropic.Op.flipMul q18 q8 (Tropic.Op.inv q18 2) q10 (Tropic.Op.divRow q18 q8 2)
   have q90 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q18 2)
   have q91 := @Cash.Proof.epsR (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) ε (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18)))
   have q92 := @Cash.Proof.preR _ (Tropic.X.NF.setup q18) (dim V) _ _ _ 1 q91
   have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   let q94 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (dim V) (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) ε (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18)))
   let q95 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q94
   have q96 := Tropic.X.NF.mul q18 ε (dim V) q8 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) ε (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q18))))
     (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 0⟩) q78) q95 rfl (Tropic.X.NF.atom q18 ε) (Tropic.X.NF.atom q18 (dim V)) q93
   have q97 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) q94
   have q98 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q97 rfl
   let q99 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨1, 0, 1⟩) q94
   have q100 := Tropic.X.NF.scale q18 q8 q10 q95 q99 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q89 q90) q96 q98
   let q101 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.M t) (nat_lit 1) q94
   let q102 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨5, 0, 0⟩) q101
   have q103 := @Cash.Proof.preL _ (Tropic.X.NF.setup q18) (Tilt.M t) _ _ _ 1 q97
   have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 1⟩) (⟨5, 0, 0⟩) q103 rfl
   have q105 := Tropic.X.NF.mul q18 q7 q10 q11 q87 q99 q102 (@Eq.refl (Scale.R G) q11) q88 q100 q104
   have q106 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q18) q82 q102
   let q107 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q18) q102 q82
   have q108 := Tropic.X.NF.add q18 q5 q11 q12 q82 q102 q107 rfl q83 q105 q106
   have q110 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) q101
   have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q110 rfl
   have q112 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q18) (Tilt.B t) (nat_lit 1) q78)
   have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨4, 0, 0⟩) (⟨8, 0, 0⟩) (⟨32, 0, 0⟩) q112 rfl
   have q114 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨20, 0, 0⟩) q101) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨32, 0, 0⟩) (@Cash.Proof.pre (Scale.R G)
     (Tropic.X.NF.setup q18) (Tilt.B t) (nat_lit 1) q78))
   have q115 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q18) _ _ _ _ _ _ q111 q113 q114
   have q123 := fun (q121 : Tropic.Good q18 false false q63) => @Iff.mp (0 < Tilt.B t) (¬Tropic.Good q18 true true (Tilt.B t)) (Tropic.Op.ltNot q18 q26 (Tilt.B t)) (@Tilt.B_pos G t) (@Iff.mp _ _ q64 (@Tropic.Step.of_zero q18 q63 _ q121))
   let q124 := Tropic.Op.inv q18 (dim V)
   have q125 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 2 (Tilt.M t) 29 rfl rfl
   have q126 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 3 q14 29 rfl rfl
   have q127 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 4 q15 29 rfl rfl
   have q128 := Tropic.Mag.ofMul _ _ _ _ q125 _ _ q126 _ _ q127 (@Eq.refl (Scale.R G) q15) q72
   have q129 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q128)
   have q132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q136 := fun (q130 : ¬Tropic.Cmp q18 q20 (Tilt.B t) q4) => have q131 := (Tropic.X.D.small q18 false (Tilt.B t) false q4 q76 q77 q130 :); have q133 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q131 q132)
     (Tropic.X.NF.atom q18 (Tilt.B t)) :); have q134 := (Tropic.Step.of_zero q18 q63 true (Iff.mpr q65 q133) :);
     (@Iff.mp (0 < Tilt.B t) (¬Tropic.Good q18 true true (Tilt.B t)) (Tropic.Op.ltNot q18 q26 (Tilt.B t)) (@Tilt.B_pos G t) (Iff.mp q64 q134) :)
   have q137 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q68
   have q139 := Tropic.Step.inv_good q18 (dim V) q124 rfl true true
   have q140 := Tropic.Step.inv_good q18 (dim V) q124 rfl false false
   have q143 := fun (q138 : Tropic.Good q18 false false (dim V)) => have q141 := (Iff.mp q139 (Tropic.Step.of_zero _ _ true (Iff.mpr q140 q138)) :);
     (@Iff.mp (0 < dim V) (¬Tropic.Good q18 true true (dim V)) (Tropic.Op.ltNot q18 q26 (dim V)) pos q141 :)
   have q144 := Tropic.Step.prod_nz q18 q4 (dim V) q5 rfl q137 q143
   have q145 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 14 q4 29 rfl rfl
   have q146 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 5 (dim V) 29 rfl rfl
   have q147 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 15 q5 29 rfl rfl
   have q148 := Tropic.Mag.ofMul _ _ _ _ q145 _ _ q146 _ _ q147 (@Eq.refl (Scale.R G) q5) q144
   have q149 := Tropic.Mag.ofUnit _ _ p _ q148
   have q150 := Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.negUnit q18 _ _ (@Tropic.Mag.ofInv q18 _ _ _ q146 q124 _ (@Tropic.spot_intro q18 _ 11 q124 29 rfl rfl) rfl q143))
   have q153 := fun (q151 : Tropic.Good q18 false false q124) => @Iff.mp (0 < dim V) (¬Tropic.Good q18 true true (dim V)) (Tropic.Op.ltNot q18 q26 (dim V)) pos (@Iff.mp _ _ q139 (@Tropic.Step.of_zero q18 q124 _ q151))
   have q154 := Tropic.Step.prod_nz q18 q14 q124 (q14 / dim V) (Tropic.Op.divRow q18 q14 (dim V)) q71 q153
   have q155 := Tropic.Mag.ofMul _ _ _ _ q126 _ _ (@Tropic.spot_intro q18 _ 11 q124 29 rfl rfl) _ _ (@Tropic.spot_intro q18 _ 1 _ 29 rfl rfl) (Tropic.Op.divRow q18 q14 (dim V)) q154
   have q156 := Tropic.Mag.ofUnit _ _ p _ q155
   have q159 := Tropic.Step.prod_nz q18 (Tilt.B t) (Tilt.B t) q34 rfl q68 q68
   have q160 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 16 (Tilt.B t) 29 rfl rfl
   have q161 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 17 q34 29 rfl rfl
   have q162 := Tropic.Mag.ofMul _ _ _ _ q160 _ _ q160 _ _ q161 (@Eq.refl (Scale.R G) q34) q159
   have q163 := Tropic.Mag.ofUnit _ _ p _ (Tropic.Mag.negUnit _ _ _ q162)
   have q168 := fun (q164 : ¬Tropic.Cmp q18 q20 q4 (Tilt.B t)) => have q165 := (Tropic.X.D.small q18 false q4 false (Tilt.B t) q36 (Tropic.X.NF.atom q18 (Tilt.B t)) q164 :); have q166 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q165 q75) q77 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136) q68 q166 :)
   have q169 := Tropic.Mag.weak _ _ _ _ _ _ q145 _ _ q160 (Classical.byContradiction q168) q137 (Tropic.Mag.twoMark q18 p)
   have q170 := Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.ofInv q18 _ _ _ q160 q63 _ (@Tropic.spot_intro q18 _ 13 q63 29 rfl rfl) rfl q68)
   have q171 := Tropic.Mag.plus _ _ _ _ q170 _ (Tropic.Mag.plus _ _ _ _ q163 _ q169)
   have q174 := Tropic.Step.inv_good q18 (Tilt.B t) q63 rfl true false
   have q177 := fun (q175 : ¬Tropic.Good q18 true false q63) => @Iff.mp (0 < Tilt.B t) (¬Tropic.Good q18 true true (Tilt.B t)) (Tropic.Op.ltNot q18 q26 (Tilt.B t)) (@Tilt.B_pos G t) (@Iff.mp _ _ q64 (@Tropic.Step.sign_cover q18 q63 q175))
   have q178 := Tropic.X.D.good q18 true q34 false (Tilt.B t) q36 (Tropic.X.NF.atom q18 (Tilt.B t)) (Iff.mp q174 (Classical.byContradiction q177))
   have q179 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q18) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q18) q28 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q37))
   have q181 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q179 q180
   have q182 := Tropic.X.D.good _ _ q34 _ _ _ q47 q48
   have q183 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q18) (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q18) (⟨0, 1, 0⟩) q37)
   have q184 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q18) _ _ _ _ _ q54 q183
   have q188 := fun (q172 : ¬Tropic.Cmp q18 q20 q34 (Tilt.M t)) => have q173 := (Tropic.X.D.small q18 true q34 true (Tilt.M t) q28 (Tropic.X.NF.atom q18 (Tilt.M t)) q172 :); have q185 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q173 q30) (Tropic.X.D.plus _ _ _ _ _ _ q178 q182 q181) q184 :); have q186 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q18 (Tilt.B t) q34 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q185 q38 q42) :);
     (Tropic.Step.prod_nz q18 (Tilt.B t) (Tilt.B t) q34 rfl q68 q68 q186 :)
   have q189 := Tropic.Mag.weak _ _ _ _ _ _ q161 _ _ q125 (Classical.byContradiction q188) q159 (Tropic.Mag.twoMark q18 p)
   have q193 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 13 q63 29 rfl rfl
   have q194 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 1 (q14 / dim V) 29 rfl rfl
   have q195 := @Iff.mp _ (¬Tropic.Cmp q18 p (q14 / dim V) q63) (@Iff.refl _) big
   have q196 := Tropic.checked q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14)) (Tropic.fork q18 5
                                        (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10 (Tropic.fork q18 9
     (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h => Tilt.B t) fun h =>
     q34)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot
     (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 1))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 16)) (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))))))) 29 rfl rfl
   have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q18) _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q221 := fun (q217 : ¬Tropic.Cmp q18 q20 (Tilt.M t) q7) => have q218 := (Tropic.X.D.small q18 false (Tilt.M t) false q7 q87 q88 q217 :); have q220 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q218 q219)
     (Tropic.X.NF.atom q18 (Tilt.M t)) :); (Tropic.Step.cmp_link _ q20 _ _ q61 q68 q220 :)
   have q225 := fun (q216 : ¬Tropic.Cmp q18 q20 q7 (Tilt.M t)) => have q222 := (Tropic.X.D.small q18 false q7 false (Tilt.M t) q28 (Tropic.X.NF.atom q18 (Tilt.M t)) q216 :); have q223 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q222 q86) q88 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) (Tropic.Step.cmp_link _ q20 _ _ q61 q68) q223 :)
   have q226 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221) (Tropic.Step.cmp_link _ q20 _ _ q61 q68)
   have q227 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q18 _ 7 q7 29 rfl rfl) _ _ q125 (Classical.byContradiction q225) q226 (Tropic.Mag.twoMark q18 p)
   have q228 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 8 q10 29 rfl rfl
   have q229 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 6 q8 29 rfl rfl
   have q231 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 10 q13 29 rfl rfl
   have q232 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 12 q12 29 rfl rfl
   have q238 := Tropic.spot_intro q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14))
                                           (Tropic.fork q18 5 (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10
     (Tropic.fork q18 9 (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h =>
     Tilt.B t) fun h => q34)))) }) 0 ε 29 rfl rfl
   have q239 := @Iff.mp _ (¬Tropic.Cmp q18 p (q14 / dim V) ε) (@Iff.refl _) k
   have q240 := Tropic.checked q18 ({ base := 29, env := Tropic.fork q18 8 (Tropic.fork q18 3 (Tropic.fork q18 1 (Tropic.fork q18 0 (fun h => ε) fun h => q14 / dim V) (Tropic.fork q18 2 (fun h => Tilt.M t) fun h => q14)) (Tropic.fork q18 5
                                        (Tropic.fork q18 4 (fun h => q15) fun h => dim V) (Tropic.fork q18 6 (fun h => q8) (Tropic.fork q18 7 (fun h => q7) fun h => q10)))) (Tropic.fork q18 12 (Tropic.fork q18 10 (Tropic.fork q18 9
     (fun h => q11) fun h => q13) (Tropic.fork q18 11 (fun h => q124) fun h => q12)) (Tropic.fork q18 14 (Tropic.fork q18 13 (fun h => q63) fun h => q4) (Tropic.fork q18 15 (fun h => q5) (Tropic.fork q18 16 (fun h => Tilt.B t) fun h =>
     q34)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
     (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
     (Nat.pow 29 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))))))) 29 rfl rfl
   have q242 := fun (q1 : ¬Much p q13 q15) => have q24 := (fun (q23 : ¬Tropic.Cmp q18 p q15 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q118 := (fun (q22 : ¬Tropic.Cmp q18 q20 q13 q12) =>
     have q109 := (Tropic.X.D.small q18 false q13 false q12 q107 q108 q22 :); have q116 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q109 q115) (@Tropic.X.NF.scale q18 q12 q13 q107 _ 0 4 3 0 rfl
     (@Tropic.Op.scaleMul q18 _ q12 q13 1 4 rfl (@Tropic.Op.castRow q18 4)) q108 q115) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q72 q116 :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q24) q72 :); have q157 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 _ p p q15 _ q127 q13 _ (@Tropic.spot_intro q18 _ 10 q13 29 rfl rfl) (Classical.byContradiction q24) q72 (@Tropic.Mag.rootMark q18 p)) _
     (Tropic.Mag.plus _ _ _ _ q150 _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q149) _ q157 :); have q198 := (fun (q120 : Tropic.Cmp q18 q20 q12 q5) => have q190 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q18 _ p q20 q12 _ (@Tropic.spot_intro q18 _ 12 q12 29 rfl rfl) q5 _ q147 q120 (@Tropic.Step.cmp_link q18 q20 q13 q12 (Classical.byContradiction q118) q119) (Tropic.Mag.twoMark q18 p)) _ q189 :);
     have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q18 _ p q20 q13 _ (@Tropic.spot_intro q18 _ 10 q13 29 rfl rfl) q12 _ (@Tropic.spot_intro q18 _ 12 q12 29 rfl rfl) (Classical.byContradiction q118) q119
     (Tropic.Mag.twoMark q18 p)) _ q190 :); have q192 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q171 _ q191) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ q193 _ _ q194 q195 q123 _ q192 q196 :);
     (Tropic.Mag.finish _ _ q197 :) :); have q199 := (Tropic.X.D.small q18 false q12 false q5 q82 q83 q198 :); have q203 := (fun (q21 : ¬Tropic.Cmp q18 q20 q12 q11) => have q200 := (Tropic.X.D.small q18 false q12 false q11 q102 q105 q21 :);
     have q201 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q199 q200 q106) q108 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q119 q201 :) :); have q204 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q118) q119 :); have q208 := (fun (q19 : ¬Tropic.Cmp q18 q20 q10 q8) => have q205 := (Tropic.X.D.small q18 false q10 false q8 q95 q96 q19 :); have q206 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q205 q98) q100 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q204 (Tropic.Step.prod_right q18 q7 q10 q11 rfl q206) :) :); have q211 := (fun
     (q209 : Tropic.Good q18 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q204 (Tropic.Step.prod_right q18 q7 q10 q11 rfl q209) :); have q213 := (fun (q16 : Tropic.Good q18 false false ε) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q208) q211 (Tropic.Step.prod_left q18 ε (dim V) q8 rfl q16) :); have q214 := (Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.ofUnit q18 _ p _ (@Tropic.Mag.ofMul q18 _ ε _
     (@Tropic.spot_intro q18 _ 0 ε 29 rfl rfl) _ _ q146 q8 _ (@Tropic.spot_intro q18 _ 6 q8 29 rfl rfl) rfl (@Tropic.Step.cmp_link q18 q20 q10 q8 (Classical.byContradiction q208) q211))) :); have q215 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q18 _ p _ (@Tropic.Mag.ofMul q18 _ q7 _ (@Tropic.spot_intro q18 _ 7 q7 29 rfl rfl) q10 _ (@Tropic.spot_intro q18 _ 8 q10 29 rfl rfl) q11 _ (@Tropic.spot_intro q18 _ 9 q11 29 (@Eq.refl (Scale.R G) q11) rfl) (@Eq.refl
     (Scale.R G) q11) (@Tropic.Step.cmp_link q18 q20 q12 q11 (Classical.byContradiction q203) q204))) _ (@Tropic.Mag.plus q18 _ p _ (@Tropic.Mag.weak q18 _ p p q15 _ q127 q13 _ (@Tropic.spot_intro q18 _ 10 q13 29 rfl rfl)
     (Classical.byContradiction q24) q72 (@Tropic.Mag.rootMark q18 p)) _ q150) :); have q230 := (Tropic.Mag.weak _ _ _ _ _ _ q228 _ _ q229 (Classical.byContradiction q208) q211 (Tropic.Mag.twoMark q18 p) :);
     have q233 := (Tropic.Mag.weak _ _ _ _ _ _ q231 _ _ q232 (Classical.byContradiction q118) q119 (Tropic.Mag.twoMark q18 p) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ q232 _ _ (@Tropic.spot_intro q18 _ 9 q11 29 (@Eq.refl
     (Scale.R G) q11) rfl) (Classical.byContradiction q203) q204 (Tropic.Mag.twoMark q18 p) :); have q235 := (Tropic.Mag.plus _ _ _ _ q230 _ (Tropic.Mag.plus _ _ _ _ q233 _ q234) :); have q236 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q156 _ q227) _ q235 :); have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q214 _ q215) _ q236 :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ q238 _ _ q194 q239 q213 _ q237 q240 :);
     (Tropic.Mag.finish _ _ q241 :)
   exact Classical.byContradiction q242)

namespace Slice
variable {F : Bay (room Ω pos) p} {R R' : (room Ω pos).Ray} {i j : ℤˢ}
    (s : Slice F R R' i j)

/-- Slice sector is packed, by complements. -/
theorem packed : s.tray.Packed p := by
  obtain ⟨a,k,x⟩ := Room.half_compl (s.wave.compl i)
  obtain ⟨b,l,y⟩ := Room.half_compl (s.wave.compl j)
  exact ⟨_,_,max a b,by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 qi3
                         let q2 := max a b
                         let q3 := Tray.share (tray s)
                         have q5 := @Scale.instIsStrictOrderedRingR G
                         let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                         let q7 := Tropic.Step.two q6
                         have q11 := Tropic.Step.inv_good q6 q3 (q3⁻¹) rfl false false
                         have q15 := fun (q10 : Tropic.Good q6 false false q3) => have q12 := (Tropic.Step.of_zero q6 (q3⁻¹) true (Iff.mpr q11 q10) :); have q13 := (Iff.mp (Tropic.Step.inv_good q6 q3 (q3⁻¹) rfl true true) q12 :);
                           (@Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@Tray.share_pos G κ C (room Ω pos) (tray s)) q13 :)
                         let q17 := Tropic.Op.sub q6 q2 b
                         have q18 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 3 (Tropic.Step.one q6) 15 rfl rfl
                         have q19 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q18)
                         have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ p _ q19) 2
                         have q24 := fun (q22 : Tropic.Good q6 false false q3⁻¹) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q3) (@Tray.share_pos G κ C (room Ω pos) (tray s)) (@Iff.mp _ _
                           (Tropic.Step.inv_good q6 q3 (q3⁻¹) rfl true true) (@Tropic.Step.of_zero q6 _ _ q22))
                         have q25 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) _ _ q18 (thick s) q24 (Tropic.Mag.rootMark q6 p)
                         have q28 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 0 b 15 rfl rfl
                         have q29 := @Iff.mp _ (¬Tropic.Cmp q6 p (Tropic.Step.one q6) b) (Iff.refl (¬Grow p 1 b)) l
                         have q30 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))) 15 rfl rfl
                         have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 15 rfl rfl) a _ (@Tropic.spot_intro q6 _ 7 a 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl)
                           (@Tropic.Op.subRow q6 q2 a)) _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q17 _ (@Tropic.spot_intro q6 _ 2 q17 15 rfl rfl) b _ q28 q2 _ (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 b)))
                         have q37 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q17 _ (@Tropic.spot_intro q6 _ 2 q17 15 rfl rfl) b _ q28 q2 _ (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl)
                           (@Tropic.Op.subRow q6 q2 b)))
                         have q38 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 2 q17 15 rfl rfl
                         have q44 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 4 q3 15 rfl rfl
                         have q45 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 1 q2 15 rfl rfl
                         have q47 := Tropic.Mag.ofUnit _ _ p _ (@Tropic.Mag.ofInv q6 _ q3 _ q44 _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) rfl q15)
                         have q52 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 7 a 15 rfl rfl
                         have q58 := Tropic.spot_intro q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) 6 (Tropic.Op.sub q6 q2 a) 15 rfl rfl
                         have q68 := Tropic.checked q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h => Tropic.Step.one q6)) (Tropic.fork q6 5
                           (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a) fun h => a)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                         have q70 := fun (q1 : ¬Much p q2 q3) => have q9 := (fun (q8 : ¬Tropic.Cmp q6 p q3 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q16 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q9) q15 :);
                           have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q6 _ p p q3 _ (@Tropic.spot_intro q6 _ 4 q3 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl) (Classical.byContradiction q9) q15
                           (@Tropic.Mag.rootMark q6 p)) :); have q32 := (fun (q4 : Tropic.Cmp q6 q7 q2 b) => have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q6 _ p q7 q2 _ (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl) b _
                           (@Tropic.spot_intro q6 _ 0 b 15 rfl rfl) q4 q16 (@Tropic.Mag.twoMark q6 p)) :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ p _ (@Tropic.Mag.ofInv q6 _ q3 _
                           (@Tropic.spot_intro q6 _ 4 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) rfl q15)) _ q26 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q18 q29 (Tropic.Step.cmp_link _ _ _ _ q4 q16) _
                           (Tropic.Mag.plus _ _ _ _ q21 _ q27) q30 :); (Tropic.Mag.finish _ _ q31 :) :); have q41 := (fun (q36 : ¬Tropic.Cmp q6 q7 q2 q17) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0))
                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q32) (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q38 q36) :); (Tropic.Lin.finish _ _ _ _ false _
                           (@Tropic.spot_intro q6 _ 1 q2 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q37 _ q39) 0 (@Tropic.checked q6 _ _ 15 rfl rfl) q16 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q16 :);
                           have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q45 (Classical.byContradiction q9) q15 (Tropic.Mag.rootMark q6 p) :); have q48 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) :);
                           have q51 := (fun (q35 : Tropic.Promo q6 true q17 a) => have q43 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q42 :); have q49 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.plus q6 _ p _
                           (@Tropic.Mag.weak q6 _ p q7 q2 _ q45 q17 _ q38 (Classical.byContradiction q41) q16 (@Tropic.Mag.twoMark q6 p)) _ (@Tropic.Mag.weak q6 _ p q7 q17 _ q38 a _ (@Tropic.spot_intro q6 _ 7 a 15 rfl rfl)
                           (Tropic.Step.promo_cmp _ _ _ _ q35) q42 (@Tropic.Mag.twoMark q6 p))) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 a 15 rfl rfl) _ _ q18 (@Iff.mp _ _ (@Iff.refl _) k) q43 _
                           (Tropic.Mag.plus _ _ _ _ q48 _ q49) (@Tropic.checked q6 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q34) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q51) :); have q56 := (fun (q54 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q2 a)) => Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q41) q16 (Tropic.Op.maxComp q6 a b q54) :); have q57 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q56) :); have q63 := (fun (q60 : Tropic.Good q6 true true q17) =>
                           have q61 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q6 a b) q60 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q16 q61 :) :); have q65 := (fun (q33 : ¬Tropic.Promo q6 false q17 b) =>
                           have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.Lin.ofNotPromo q6 _ q17 _ b _ q28 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))
                           (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q58 q57) :); (Tropic.Lin.finish q6 ({ base := 15, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => b) fun h => q2) (Tropic.fork q6 2 (fun h => q17) fun h =>
                                                                                                      Tropic.Step.one q6)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q3) fun h => q3⁻¹) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q2 a)
                           fun h => a)) }) true q17 true (Tropic.Pack.spot (Nat.pow 15 2)) (@Tropic.spot_intro q6 _ 2 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                           (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q59) 0 (@Tropic.checked q6 _ _ 15 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q65) :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q7 q7 q2 _ q45 q17 _ q38 (Classical.byContradiction q41) q16 (@Tropic.Mag.rootMark q6 q7)) _
                           (@Tropic.Mag.weak q6 _ q7 q7 q17 _ q38 b _ q28 q66 q42 (@Tropic.Mag.rootMark q6 q7)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q45 q32 (Tropic.Step.cmp_link _ q7 _ _ q66 q42) _ q67 q68 :);
                           (Tropic.Mag.finish _ _ q69 :)
                         exact Classical.byContradiction q70),
    fun w => (R' w).antitone (by exact_mod_cast sub_le_sub_left s.le 1),
    x.mono (le_max_left ..),y.mono (le_max_right ..)⟩

/-- Covariance for the slice channel, given invariance of
the slicing ray. -/
theorem follows {g : HPerm Ω} (k : R.pull g ≈ᵣ[p] R)
    {X Y} (x : X.Whole p) (y : Y.Whole p) (e : X.pull g ≈ᵣ[p] Y) :
    s.tray.Follows p g (s.tray.see X) (s.tray.see Y) := by
  have eq := k.high (s.wave.fst.pull g).integral s.wave.fst.integral
  exact s.thick.follows (eq j) (eq i) x y e

end Slice
end OAI.NumberTheory.RankCircuits.XTR.Lab
