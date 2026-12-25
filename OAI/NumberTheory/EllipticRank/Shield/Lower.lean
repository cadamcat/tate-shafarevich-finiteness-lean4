-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Probe

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

variable [Pages z] (a : Stencil)

lemma row_rank (i) (f) {g : (t.spot a i).End}
    (h : (t.trim (a.atTime i)).comp f = g.comp (t.trim (a.atTime i))) :
    (t.row a f i).rank = ((t.P a _ .canon i).comp g).rank := by
  rw [row, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc, h, ← Hom.comp_assoc,
    Hom.rank, Hom.range, Hom.image_comp, Hom.image_top, (t.trim_surj _).range]
  rfl

lemma scan_diag [z.G.Small a.I] (f : t.Can.End)
    (h : ∀ i, f.comp (t.P a t.s .canon i) = (t.P a t.s .canon i).comp f) :
    t.scan a f = Scale.sum (fun i => (t.row a f i).rank) := by
  rw [t.scan_rank]
  refine le_antisymm (rank_pi_le (by exact fun I => legal_spot t a I) (by exact fun I => Plot.app (legal_row t a I) (legal_auto f I))) ?_
  refine le_trans ?_ (le_rank_pi (m := t.P a t.s .canon)
    (by exact fun I => legal_spot t a I) (by exact fun I => Plot.app (legal_row t a I) (legal_auto f I)) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto t.s I)) (legal_auto Mode.canon I)) (fun i j hij => ?_))
  · apply le_of_eq
    congr 1; funext i
    rw [row, Hom.comp_assoc, Hom.comp_assoc, h i,
      ← Hom.comp_assoc (t.P ..), t.P_idem a t.live z.valid_canon]
  · rw [row, Hom.comp_assoc, Hom.comp_assoc, h j,
      ← Hom.comp_assoc (t.P ..), t.P_zero a t.live z.valid_canon hij.ne]
    ext; simp

abbrev weight (i) := z.G.res (density (t.tile a i))

omit [Pages z] in
lemma density_bounds (i) : 0 ≤ density (t.tile a i) ∧ density (t.tile a i) ≤ 1 := by
  have ne := z.nonempty
  generalize t.tile a i = c
  (suffices q0 : ∀ (capture : Type), (Nonempty capture) → ∀ (x11 : Fintype capture), ∀ (x12 : capture → Bool), @And (@LE.le ℝ _ 0 ((∑ s, if x12 s = true then 1 else 0) / Nat.cast (Fintype.card capture))) (@LE.le ℝ _
     ((∑ s, if x12 s = true then 1 else 0) / Nat.cast (Fintype.card capture)) 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.L
      let q10 := FintObj q4
      let q17 := Swatch q4
      have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q35 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) => have q33 := (fun
        (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run (q7.run i)))) (q9 : Rep q7.stage (I := q10) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run (q7.run i)))) idxFin q8) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q7) :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Bool) _ (fun i => Bool) q11 (@Transfer.tr_std q7.stage Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q12 :); have q32 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q7.run (q14.run i))) → Bool) (q16 : Rep q14.stage c q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage ℝ 0) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q5.run (q7.run
        (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q5) q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) q10 _ idxFin _ (fun i =>
        q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Bool) q17 _ c _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@density._proof_1 q4 qi1 c) _ q21 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (density c) _ (fun i => (∑ s, if q15 i s = true then 1 else 0) / Nat.cast (Fintype.card (q2 (q5.run (q7.run (q14.run i)))))) q18 q22 :);
        have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (density c) _ (fun i => (∑ s, if q15 i s = true then 1 else 0) / Nat.cast (Fintype.card
        (q2 (q5.run (q7.run (q14.run i)))))) (@Transfer.Prog.models_empty q14.stage) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q25 (@Transfer.tr_std q14.stage ℝ 1) :);
        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q30 := (fun (q28 : ShelfModel.Sample) => q0 _ (q6 (q7.run (q14.run q28))) (q8 (q14.run q28)) (q15 q28) :); have q31 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q24 q27) q30 :); (Transfer.doneBase q14.stage _ q31 :) :); (Transfer.discharge _ _ q17 _ _ q13 q32 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q5))) q33 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ q3) q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q37 :)
      exact Transfer.doneClose _ _ q39); clear ne c; intro capture ne capture c)
  constructor
  · exact div_nonneg (Finset.sum_nonneg (by intros; split <;> norm_num)) (by positivity)
  · apply (div_le_one (by positivity)).mpr
    simpa using (Finset.sum_le_sum (g := fun _ => 1) (s := Finset.univ)
      (f := fun j => if c j then (1:ℝ) else 0) (by intros; split <;> norm_num))

omit [Pages z] in
lemma legal_weight : Legal (t.weight a) := z.G.legal_res_of_mod (by (rename_i p4_1; exact fun I => @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (Stencil.I a)) (fun i x => NSA.Obj.El.{0} (fixed.{0} Real)) (internalSpace.{1} Dyn.{0})
                                                                       (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (Stencil.I a)) (fun i x => instLawElInternalSpaceDyn.{0} (fixed.{0} Real)) (fun i i_1 => @density
                                                                       (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1 (@tile plain z p4_1 t a i_1)) fun J r x a_1 => @Transfer.Prog.plot_read.{1, 0} J
                                                                       (@Sigma.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2) fun ρ => ρ.1.2 → Bool) (fun ρ => Real) (fun ρ =>
                                                                       @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (@Finset.sum.{0, 0} ρ.1.1.2 Real Real.instAddCommMonoid
                                                                       (@Finset.univ.{0} ρ.1.1.2 ρ.1.2) fun s => @ite.{1} Real (@Eq.{1} Bool (ρ.2 s) true) (instDecidableEqBool (ρ.2 s) true) (@OfNat.ofNat.{0} Real (nat_lit 1)
                                                                       (@One.toOfNat1.{0} Real Real.instOne)) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))) (@Nat.cast.{0} Real Real.instNatCast
                                                                       (@Fintype.card.{0} ρ.1.1.2 ρ.1.2))) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2) (fun ρ =>
                                                                       ρ.1.2 → Bool) (Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ =>
                                                                       Fintype.{0} ρ.2) (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type)
                                                                       (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (@idxFin.{0} (@Sheets.toChassis plain
                                                                       (@Plates.toSheets plain z)).L p4_1)) (@tile plain z p4_1 t a (x i))) (fun i => fixed.{0} Real) (fun i => @density._proof_1 (@Sheets.toChassis plain
                                                                       (@Plates.toSheets plain z)).L p4_1 (@tile plain z p4_1 t a (x i))) (@Transfer.Prog.plot_push.{1, 0} J (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ =>
  Fintype.{0} ρ.2) (fun ρ => ρ.1.2 → Bool) (fun i => Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Fintype.{0} ρ.2)
  (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)
  (@idxFin.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L p4_1)) (fun i => @tile plain z p4_1 t a (x i)) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ =>
  Fintype.{0} ρ.2)))) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2))))
  (instAllLegalEl.{1} (fixed.{1} (Option.{1} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Fintype.{0} ρ.2)))) (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Fintype.{0} ρ.2)
    (FintObj.{0} (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain
    (@Plates.toSheets plain z)).L) (@idxFin.{0} (@Sheets.toChassis plain
    (@Plates.toSheets plain z)).L p4_1)) J) (@Transfer.Prog.plot_read.{1, 0} J (@Sigma.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) fun ρ => ρ.1.2 → Nat) (fun ρ => ρ.1.1.2 → Bool) (fun ρ => @Function.comp.{1, 1, 1} ρ.1.1.2 Nat Bool ρ.1.2 ρ.2) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) (fun ρ => ρ.1.2 → Nat) (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) Button (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Stencil.switch a (x i))) (@index plain z p4_1 t)) (fun i => Swatch (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => @select._proof_1 (@Sheets.toChassis plain (@Plates.toSheets plain z)).L (@index plain z p4_1 t) (Stencil.switch a (x i))) (@Transfer.Prog.plot_push.{1, 0} J (@Sigma.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) fun ρ => Nat → Bool) (fun ρ => ρ.1.2 → Nat) (fun i => Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => Transfer.Prog.push.{1, 0} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) Button (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (Stencil.switch a (x i))) (fun i => @index plain z p4_1 t) (@Transfer.Prog.plot_push.{1, 0} J (@Sigma.{0, 1} PUnit.{1} fun ρ => Type) (fun ρ => Nat → Bool) (fun i => Button) (fun i => Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) (fun i => Stencil.switch a (x i)) (@legal_auto.{2, 2} (NSA.Obj.El.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (internalSpace.{2} Dyn.{1}) (instLawElInternalSpaceDyn.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (instAllLegalEl.{1} (fixed.{1} (Option.{1} (@Sigma.{0, 1} PUnit.{1} fun ρ => Type)))) (Transfer.Prog.push.{0, 1} PUnit.{1} (fun ρ => Type) (@GermKit.U.standard.{2} (Type 1) Type) Transfer.Prog.empty (@Sheets.toChassis plain (@Plates.toSheets plain z)).L) J) (@Transfer.Prog.plot_read.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) fun ρ => Fin ρ.2) (fun ρ =>
  Nat → Bool) (fun ρ k => @decide (@Eq.{1} Nat (ρ.1.1.2 k) (@Fin.val ρ.1.2 ρ.2)) (instDecidableEqNat (ρ.1.1.2 k) (@Fin.val ρ.1.2 ρ.2))) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) (fun ρ => Fin ρ.2) (Stencil.I a) (Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) (x i)) (fun i => Button) (fun i => Stencil.switch._proof_1 a (x i)) (@Transfer.Prog.plot_push.{0, 0} J (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat) (fun ρ => Fin ρ.2) (fun i => Stencil.I a) (fun i => Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) x (@legal_auto.{1, 1} (NSA.Obj.El.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (instAllLegalEl.{0} (fixed.{0} (Option.{0} (@Sigma.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) fun ρ => Nat)))) (Transfer.Prog.push.{0, 0} (@Sigma.{0, 0} PUnit.{1} fun ρ => Nat → Nat) (fun ρ => Nat) (fixed.{0} Nat) (Transfer.Prog.push.{0, 0} PUnit.{1} (fun ρ => Nat → Nat) (Line (fixed.{0} Nat)) Transfer.Prog.empty a.2) a.1) J) ‹@Plot.{1, 1} J (fun i => NSA.Obj.El.{0} (Stencil.I a)) (internalSpace.{1} Dyn.{0}) (fun i => instLawElInternalSpaceDyn.{0} (Stencil.I a)) x›))) (@legal_auto.{1, 1} (NSA.Obj.El.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (internalSpace.{1} Dyn.{0}) (instLawElInternalSpaceDyn.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (instAllLegalEl.{0} (Line (@Sheets.toChassis plain (@Plates.toSheets plain z)).L)) (@index plain z p4_1 t) J)))))) (
                                                                                     fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1
                                                                                                  let q2 := z.toSettings
                                                                                                  let q3 := q2.G
                                                                                                  let q4 := density (tile t a i)
                                                                                                  have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                  let q8 := q2.bar
                                                                                                  let q9 := Tropic.Step.one q7
                                                                                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                  have q11 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                  have q13 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h =>
                                                                                                    Tropic.Op.sub q7 q4 q9) }) 2 (Tropic.Op.sub q7 q4 q9) 7 rfl rfl
                                                                                                  have q14 := @Iff.mp (q4 ≤ 1) (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 q9)) (Tropic.Op.leSub q7 q4 q9) (And.right
                                                                                                    (@density_bounds plain z qi1 t a i))
                                                                                                  have q15 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h =>
                                                                                                    Tropic.Op.sub q7 q4 q9) }) 0 q9 7 rfl rfl
                                                                                                  have q23 := Tropic.spot_intro q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h =>
                                                                                                    Tropic.Op.sub q7 q4 q9) }) 1 q4 7 rfl rfl
                                                                                                  have q25 := Tropic.checked q7 ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h =>
                                                                                                    Tropic.Op.sub q7 q4 q9) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                                                  have q27 := fun (q1 : ¬Scale.Mod q3 q4) => have q20 := (fun (q18 : Tropic.Good q7 true true q4) => have q19 := (Tropic.Step.sign_zero q7 q4
                                                                                                    (And.left (@density_bounds plain z qi1 t a i)) q18 :); (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1 q19 :) :); have q22 := (fun
                                                                                                    (q12 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q4 q9) => have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                                    (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q4 _
                                                                                                    (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 2 _ 7 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 0 q9 7 rfl rfl) q4 _
                                                                                                    (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (@Tropic.Op.subRow q7 q4 q9))) _ q16 :); (Tropic.Lin.finish q7
                                                                                                    ({ base := 7, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q4) fun h => Tropic.Op.sub q7 q4 q9) }) true q4 true
                                                                                                    (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q4 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q17 0
                                                                                                    (@Tropic.checked q7 _ _ 7 rfl rfl) q20 :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q15 (Classical.byContradiction q22)
                                                                                                    (Tropic.Step.cmp_z q7 (Scale.v q3) q4 q9 q1) (Tropic.Mag.twoMark q7 (Scale.v q3)) :);
                                                                                                    have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q23 q1 q11 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                                                                                  exact Classical.byContradiction q27))

omit [Pages z] in
lemma legal_out_mu : Legal (fun i => z.G.res (t.out a i).mu) :=
  z.G.legal_res_of_mod (by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) (Plot.app (legal_out t a J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
    (legal_out t a J) ‹Plot x›))))))) (fun i => by
    have h : z.Live (t.out a i) := t.cut_live _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toParams
     let q3 := q2.toSettings
     let q4 := q3.G
     let q5 := out t a i
     have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Scale.v (Params.d q2)
     let q10 := q3.bar
     let q11 := Tropic.Step.one q8
     have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
     let q13 := Scale.v q3.r
     have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
     let q16 := Slot.t q5
     let q17 := Tropic.Step.zero q8
     have q19 := fun (q15 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5) (Tropic.Step.of_zero q8 q16 true q15)
     let q21 := HB.ell (Slot.I q5)
     have q23 := fun (q20 : Tropic.Good q8 false false q21) => @Iff.mp (0 < q21) (¬Tropic.Good q8 true true q21) (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5)) (Tropic.Step.of_zero q8 q21 true q20)
     let q24 := q16 * Slot.ell q5
     let q25 := Params.slotCap q2
     let q26 := Params.floorWide q2
     let q27 := Scale.v q3.h
     let q28 := Scale.v q4
     let q29 := Tropic.Op.sub q8 q16 q25
     let q30 : (Tropic.Basis q8) := { base := 13, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q24) (Tropic.fork q8 2 (fun h => q16) fun h => q21)) (Tropic.fork q8 5 (Tropic.fork q8 4
                                        (fun h => Tropic.Step.cost q8 q25) fun h => q25) (Tropic.fork q8 6 (fun h => q26) fun h => Tropic.Step.cost q8 q26))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q9) fun h =>
       Tropic.Step.cost q8 q9) (Tropic.fork q8 10 (fun h => q10) fun h => q27)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q27) fun h => q28) (Tropic.fork q8 14 (fun h => Tropic.Step.cost q8 q28) (Tropic.fork q8 15
       (fun h => q29) fun h => Tropic.Op.sub q8 q11 q21)))) }
     have q31 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q24)
       (Tropic.Step.prod_nz q8 q16 q21 q24 rfl q19 q23)
     let q32 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27
     have q33 := Tropic.Mag.leftMark q8 q32 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q28 q25) q26) q9) q13) q27 (Tropic.Mag.rootMark q8 q32)
     have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     have q35 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
     have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 4 _ 13 rfl rfl) q35
     have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q31) _ q36
     let q38 := Scale.v q3.u
     have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
     have q40 := Tropic.spot_intro q8 q30 4 (Tropic.Step.cost q8 q25) 13 rfl rfl
     let q41 := Tropic.Step.two q8
     have q42 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) _ _ q40 (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q8 q32)
     have q45 := @Iff.mp _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 q16 q25) (@And.right _ _ (@And.right _ _ h))
     have q46 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q45
     have q50 := fun (q43 : ¬Tropic.Promo q8 true q16 q25) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q43 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q30 _ q16 _ (@Tropic.Lin.radd q8 q30 q29 _
       (@Tropic.spot_intro q8 q30 15 q29 13 rfl rfl) q25 _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q16 _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (@Tropic.Op.subRow q8 q16 q25))) _ q47 :);
       (Tropic.Lin.finish q8 q30 true q16 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot
          (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q48 0
          (@Tropic.checked q8 q30 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q17 q16) (Slot.t_pos q5)) :)
     have q51 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q50)
     have q52 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 2 q16 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 5 q25 13 rfl rfl) q51 q19 (Tropic.Mag.twoMark q8 q32)
     have q54 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q8 q30 _ (@Tropic.Lin.radd q8 q30 _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) q21 _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) q11 _
       (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (@Tropic.Op.subRow q8 q11 q21)))
     have q58 := fun (q56 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q21)) => @Iff.mp (q21 < 1) _ (Tropic.Op.ltNot q8 q21 q11) (Slot.ell_lt q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q21) (@Tropic.Step.sign_cover q8 _ q56))
     have q59 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q8 q30 16 _ 13 rfl rfl) (Classical.byContradiction q58)
     have q62 := fun (q53 : ¬Tropic.Cmp q8 q41 q21 q11) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q53 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))) q55 (Tropic.Pack.spot (Nat.pow 13 16)) q59 :); (Tropic.Lin.finish q8 q30 true q21 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0
                                                                          (@Tropic.checked q8 q30 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q17 q21) (HB.ell_pos (Slot.I q5))) :)
     have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q30 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (Classical.byContradiction q62) q23 (Tropic.Mag.twoMark q8 q32)
     have q64 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q52 _ q63)
     have q65 := Tropic.checked q8 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q26 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
     have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl)
     have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q26 q34)
     have q70 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q26 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
     have q71 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q26) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q8 q32)
     have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q69 _ q71)
     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 6 q26 13 rfl rfl) q67 q14 _ q72 (@Tropic.checked q8 q30 _ 13 rfl rfl)
     have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q9 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
     have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q9 (Tropic.Mag.leftMark _ _ _ _ q33))
     have q76 := @Iff.mp _ (¬Tropic.Cmp q8 q38 q9 q11) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
     have q77 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 9 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q8 q32)
     have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q75 _ q77)
     have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 8 q9 13 rfl rfl) q74 q14 _ q78 (@Tropic.checked q8 q30 _ 13 rfl rfl)
     have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 q32 _ q27 (Tropic.Mag.rootMark q8 q32))
     have q83 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q27 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
     have q84 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q27) (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q8 q32)
     have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q82 _ q84)
     have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 11 q27 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))) q14 _ q85
       (@Tropic.checked q8 q30 _ 13 rfl rfl)
     have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q34)
     have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) q87
     have q89 := @Iff.mp _ (¬Tropic.Cmp q8 q27 q28 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
     have q90 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) _ _ (@Tropic.spot_intro q8 q30 14 _ 13 rfl rfl) (Tropic.Step.cost_lb q8 q28) (Tropic.Step.cmp_z _ _ _ _ q89) (Tropic.Mag.twoMark q8 q32)
     have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q68) _ (Tropic.Mag.plus _ _ _ _ q88 _ q90)
     have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 13 q28 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q14 _ q91
       (@Tropic.checked q8 q30 _ 13 rfl rfl)
     have q94 := fun (q1 : ¬Scale.Mod q4 (Slot.mu q5)) => have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q8 q30 1 q24 13 rfl rfl) q1 q14 _
       (Tropic.Mag.plus _ _ _ _ q37 _ q64) q65 :); have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q73) q79 :); have q81 := (Tropic.Mag.joinOut _ _ _ _ q80 (@Tropic.Mag.forceOut q8 q30 q32 q9 q11 _
       (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q12 q14 _ (@Tropic.Mag.weak q8 q30 q32 q13 q10 _ (@Tropic.spot_intro q8 q30 10 q10 13 rfl rfl) q11 _
       (Tropic.spot_intro q8 q30 0 q11 13 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 q32 _ q13 q33)) (@Tropic.checked q8 q30 _ 13 rfl rfl)) :); have q93 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q81 q86) q92 :); (Tropic.Mag.finish _ _ q93 :)
     exact Classical.byContradiction q94))

variable [z.G.Small a.I]

lemma vol_formula (hz : Thin z) :
    t.vol a = Scale.sum (fun i =>
      (z.B * z.unit) * z.G.res (t.out a i).mu * t.weight a i) := by
  rw [vol,t.scan_diag]
  · congr 1; funext i
    rw [t.row_rank a i 1 (g := Hom.id _) (by ext; simp), Hom.comp_id,
      t.proj_rank (t.cut_live _) z.valid_canon hz, (t.free_can (t.cut_le _)).dim,
      ← mul_assoc]
  · intro; ext; simp

lemma cost_sum : t.cost a = Scale.sum (fun i =>
    ((t.P a (t.out a i) .canon i).comp (t.walk _)).rank) := by
  rw [cost, t.scan_diag a _ (fun _ => t.walk_lane le_rfl _)]
  congr 1; funext i
  exact t.row_rank a i _ (z.resY_powY t.live t.has z.valid_canon (t.cut_le _) _)

set_option maxHeartbeats 4000000 in
lemma cost_formula (hz : Thin z) :
    t.cost a = z.unit * Scale.sum (fun i =>
      (z.B * z.G.res (t.out a i).mu - z.G.res (z.fare t.p t.steps * (t.out a i).nu))
       * t.weight a i) := by
  rw [t.cost_sum, ← Scale.sum_mul]
  · congr 1; funext i
    have h : t.out a i ≤ t.s := t.cut_le _
    rw [t.proj_rank_comp (t.live.mono h) z.valid_canon hz _
      (fun _ => (t.walk_lane h _).symm), Hom.rank,
      z.dim_powY (t.live.mono h) t.has z.valid_canon t.load_steps, mul_assoc]
  · have nu : Legal (fun i => z.G.res (z.fare t.p t.steps * (t.out a i).nu)) :=
      z.G.legal_res_of_mod (by exact fun I => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (Params.fare z.toParams t.p ↑(steps t))) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_out t a J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2)
        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
        (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app
        (legal_out t a J) ‹Plot x›)))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
        ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
        (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_out t a J) ‹Plot x›))))))))))))) (fun i => by
        have h : z.Live (t.out a i) := t.cut_live _
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _ _
         let q2 := z.toParams
         let q3 := q2.toSettings
         let q4 := q3.G
         let q5 := out t a i
         let q6 := Slot.nu q5
         let q7 := Params.fare q2 t.p (hnatCast (steps t)) * q6
         have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
         let q10 := Scale.v q3.u
         let q11 := q3.bar
         let q12 := Tropic.Step.one q9
         have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
         let q14 := Scale.v q3.r
         have q15 := Tropic.Step.cmp_link q9 q14 q11 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
         let q16 : (Hy ℝ) := hintCast (hnatCast (steps t))
         let q17 := q16 * HPrime.log t.p
         let q18 : (Hy ℝ) := hnatCast q3.n
         let q19 := Tropic.Op.inv q9 q18
         let q20 := Slot.t q5
         let q21 := Slot.I q5
         let q22 := HB.ell q21
         let q23 := q20 * Slot.ell q5
         let q24 := (Slot.a q5)⁻¹
         let q25 := Slot.mu q5 / Slot.a q5
         let q26 := Params.slotCap q2
         let q27 := Tropic.Op.sub q9 q6 q25
         let q28 := Scale.v q3.h
         let q29 := Scale.v q4
         let q30 := Scale.v (Params.d q2)
         let q31 := Params.floorWide q2
         let q32 := Tropic.Op.sub q9 q24 q26
         let q33 := Tropic.Op.sub q9 q20 q26
         let q34 := Slot.mu q5 / Slot.b q5
         let q35 := Tropic.Op.sub q9 q34 q6
         let q36 := HB.b q21
         let q37 := HB.a q21
         let q38 : (Tropic.Basis q9) := { base := 43, env := Tropic.fork q9 16 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q7) (Tropic.fork q9 2 (fun h => q16) fun h => HPrime.log t.p))
                                            (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q17) fun h => q19) (Tropic.fork q9 6 (fun h => q17 / q18) fun h => q6))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q16 / q18)
                                            fun h => q20) (Tropic.fork q9 10 (fun h => q22) fun h => q23)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q24) fun h => q25) (Tropic.fork q9 14 (fun h => Tropic.Step.cost q9 q26)
                                            (Tropic.fork q9 15 (fun h => q26) fun h => q27))))) (Tropic.fork q9 24 (Tropic.fork q9 20 (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q11) fun h => q28) (Tropic.fork q9 19 (fun h =>
           Tropic.Step.cost q9 q28) fun h => q29)) (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => Tropic.Step.cost q9 q29) fun h => q30) (Tropic.fork q9 23 (fun h => Tropic.Step.cost q9 q30) fun h => q31))) (Tropic.fork q9 28
           (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => Tropic.Step.cost q9 q31) fun h => q32) (Tropic.fork q9 27 (fun h => q33) fun h => Tropic.Op.sub q9 q12 q22)) (Tropic.fork q9 30 (Tropic.fork q9 29 (fun h => q35) fun h => q34)
           (Tropic.fork q9 31 (fun h => Tropic.Op.sub q9 q36 q37) (Tropic.fork q9 32 (fun h => q37) fun h => q36))))) }
         have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl)
         let q40 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q29 q30) q14) q28) q10) q26) q31
         have q41 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q39)
         have q42 := Tropic.spot_intro q9 q38 3 (HPrime.log t.p) 43 rfl rfl
         have q57 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.sharp) q18 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
         have q59 := fun (q56 : Tropic.Good q9 false false q19) => have q58 := (Iff.mp (Tropic.Step.inv_good q9 q18 q19 rfl false false) q56 :); (Tropic.Step.cmp_z _ _ _ _ q57 q58 :)
         have q63 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q40 _ q26 (@Tropic.Mag.leftMark q9 q40 _ q31 (@Tropic.Mag.rootMark q9 q40)))
         have q64 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q63)
         let q67 := Tropic.Step.zero q9
         have q69 := fun (q66 : Tropic.Good q9 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q9 true true q20) (Tropic.Op.ltNot q9 q67 q20) (Slot.t_pos q5) (Tropic.Step.of_zero q9 q20 true q66)
         have q72 := fun (q70 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q67 q22) (HB.ell_pos q21) (Tropic.Step.of_zero q9 q22 true q70)
         have q73 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q38 9 q20 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 10 q22 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 11 q23 43 rfl rfl) rfl (Tropic.Step.prod_nz q9 q20 q22 q23 rfl q69 q72)
         have q76 := fun (q74 : Tropic.Good q9 false false q24) => @Iff.mp (0 < q37) (¬Tropic.Good q9 true true q37) (Tropic.Op.ltNot q9 q67 q37) (HB.a_pos q21) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q37 q24 rfl _ _)
           (@Tropic.Step.of_zero q9 q24 _ q74))
         have q77 := Tropic.Step.prod_nz q9 q23 q24 q25 (Tropic.Op.divRow q9 q23 q37) (Tropic.Step.prod_nz q9 q20 q22 q23 rfl q69 q72) q76
         have q78 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q38 11 q23 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 12 q24 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) (Tropic.Op.divRow q9 q23 q37) q77
         have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q73) _ (Tropic.Mag.ofUnit _ _ q40 _ q78)
         have q85 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q40 _ q26 (@Tropic.Mag.leftMark q9 q40 _ q31 (@Tropic.Mag.rootMark q9 q40)))
         have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q38 14 _ 43 rfl rfl) (@Tropic.Mag.rightMark q9 q40 _ q26 (@Tropic.Mag.leftMark q9 q40 _ q31 (@Tropic.Mag.rootMark q9 q40)))
         have q89 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q26 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
         let q90 := Tropic.Step.two q9
         have q91 := Tropic.Mag.weak _ _ _ q90 _ _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 14 _ 43 rfl rfl) (Tropic.Step.cost_lb q9 q26) (Tropic.Step.cmp_z _ _ _ _ q89) (Tropic.Mag.twoMark q9 q40)
         have q93 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q9 q38 _ (@Tropic.Lin.radd q9 q38 q27 _ (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) q25 _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) q6 _
           (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) (@Tropic.Op.subRow q9 q6 q25)))
         have q104 := @Iff.mp _ (Tropic.Good q9 true true q32) (Tropic.Op.leSub q9 q24 q26) (@And.left _ _ (@And.right _ _ h))
         have q105 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q38 26 q32 43 rfl rfl) q104
         have q110 := fun (q108 : Tropic.Good q9 true true q24) => @Iff.mp (0 < q37) (¬Tropic.Good q9 true true q37) (Tropic.Op.ltNot q9 q67 q37) (HB.a_pos q21) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q37 q24 rfl _ _) q108)
         have q112 := fun (q102 : ¬Tropic.Promo q9 true q24 q26) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) q102 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 43 15))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q38 _ q24 _ (@Tropic.Lin.radd q9 q38 q32 _
           (@Tropic.spot_intro q9 q38 26 q32 43 rfl rfl) q26 _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) q24 _ (Tropic.spot_intro q9 q38 12 q24 43 rfl rfl) (@Tropic.Op.subRow q9 q24 q26))) _ q106 :);
           (Tropic.Lin.finish q9 q38 true q24 true (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.spot_intro q9 q38 12 q24 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot
              (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26))))) q107 0
              (@Tropic.checked q9 q38 _ 43 rfl rfl) q110 :)
         have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
         have q114 := Tropic.Mag.weak _ _ _ q90 _ _ (Tropic.spot_intro q9 q38 12 q24 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) q113 q76 (Tropic.Mag.twoMark q9 q40)
         have q117 := @Iff.mp _ (Tropic.Good q9 true true q33) (Tropic.Op.leSub q9 q20 q26) (@And.right _ _ (@And.right _ _ h))
         have q118 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q9 q38 27 q33 43 rfl rfl) q117
         have q122 := fun (q115 : ¬Tropic.Cmp q9 q90 q20 q26) => have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) q115 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 43 15))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q38 _ q20 _ (@Tropic.Lin.radd q9 q38 q33 _
           (@Tropic.spot_intro q9 q38 27 q33 43 rfl rfl) q26 _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) q20 _ (Tropic.spot_intro q9 q38 9 q20 43 rfl rfl) (@Tropic.Op.subRow q9 q20 q26))) _ q119 :);
           (Tropic.Lin.finish q9 q38 true q20 true (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.spot_intro q9 q38 9 q20 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot
              (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 27))))) q120 0
              (@Tropic.checked q9 q38 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q67 q20) (Slot.t_pos q5)) :)
         have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 9 q20 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 15 q26 43 rfl rfl) (Classical.byContradiction q122) q69 (Tropic.Mag.twoMark q9 q40)
         have q125 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q9 q38 _ (@Tropic.Lin.radd q9 q38 _ _ (@Tropic.spot_intro q9 q38 28 _ 43 rfl rfl) q22 _ (Tropic.spot_intro q9 q38 10 q22 43 rfl rfl) q12 _
           (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) (@Tropic.Op.subRow q9 q12 q22)))
         have q129 := fun (q127 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q12 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q9 q22 q12) (Slot.ell_lt q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q12 q22) (@Tropic.Step.sign_cover q9 _ q127))
         have q130 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q9 q38 28 _ 43 rfl rfl) (Classical.byContradiction q129)
         have q133 := fun (q124 : ¬Tropic.Cmp q9 q90 q22 q12) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) q124 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 43 0))) q126 (Tropic.Pack.spot (Nat.pow 43 28)) q130 :); (Tropic.Lin.finish q9 q38 true q22 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q9 q38 10 q22 43 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 28)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 43 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.spot
                                                                                                  (Nat.pow 43 28)))) (Tropic.Lin.plus _ _ _ _ _ q125 _ q131) 0 (@Tropic.checked q9 q38 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q67 q22)
           (HB.ell_pos q21)) :)
         have q134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 10 q22 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) (Classical.byContradiction q133) q72 (Tropic.Mag.twoMark q9 q40)
         have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 17 q11 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
           (@Tropic.Mag.rightMark q9 q40 _ q14 (Tropic.Mag.leftMark _ _ _ _ q63))
         have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 17 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q15 _ q138
           (@Tropic.checked q9 q38 _ 43 rfl rfl)
         have q140 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
         have q141 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q28 q12) (@Iff.refl _) (And.left (And.right q140))
         have q142 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q39) _ (@Tropic.Mag.plus q9 q38 q40 _ (@Tropic.Mag.marked q9 q38 q40 q28 _ (@Tropic.spot_intro q9 q38 19 _ 43 rfl rfl) (@Tropic.Mag.rightMark q9 q40 _ q28 q63)) _
           (@Tropic.Mag.weak q9 q38 q40 q90 q28 _ (Tropic.spot_intro q9 q38 18 q28 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 19 _ 43 rfl rfl) (@Tropic.Step.cost_lb q9 q28) (@Tropic.Step.cmp_z q9 q14 q28 q12 q141)
           (Tropic.Mag.twoMark q9 q40)))
         have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 18 q28 43 rfl rfl) q141 q15 _ q142 (@Tropic.checked q9 q38 _ 43 rfl rfl)
         have q145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q38 21 _ 43 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q64)
         have q146 := @Iff.mp _ (¬Tropic.Cmp q9 q28 q29 q12) (@Iff.refl _) (@And.right _ _ (And.right q140))
         have q147 := Tropic.Mag.weak _ _ _ q90 _ _ (Tropic.spot_intro q9 q38 20 q29 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 21 _ 43 rfl rfl) (Tropic.Step.cost_lb q9 q29) (Tropic.Step.cmp_z _ _ _ _ q146) (Tropic.Mag.twoMark q9 q40)
         have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q39) _ (Tropic.Mag.plus _ _ _ _ q145 _ q147)
         have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 20 q29 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q140))) q15 _ q148
           (@Tropic.checked q9 q38 _ 43 rfl rfl)
         have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q38 23 _ 43 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q64)
         have q151 := @Iff.mp _ (¬Tropic.Cmp q9 q31 q30 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
         have q152 := Tropic.Mag.weak _ _ _ q90 _ _ (Tropic.spot_intro q9 q38 22 q30 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 23 _ 43 rfl rfl) (Tropic.Step.cost_lb q9 q30) (Tropic.Step.cmp_z _ _ _ _ q151) (Tropic.Mag.twoMark q9 q40)
         have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q39) _ (Tropic.Mag.plus _ _ _ _ q150 _ q152)
         have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 22 q30 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q15 _ q153
           (@Tropic.checked q9 q38 _ 43 rfl rfl)
         have q156 := @Iff.mp _ (¬Tropic.Cmp q9 q26 q31 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
         have q157 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q38 25 _ 43 rfl rfl) (@Tropic.Mag.rightMark q9 q40 _ q31 (@Tropic.Mag.rootMark q9 q40))
         have q158 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q31 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
         have q159 := Tropic.Mag.weak _ _ _ q90 _ _ (Tropic.spot_intro q9 q38 24 q31 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 25 _ 43 rfl rfl) (Tropic.Step.cost_lb q9 q31) (Tropic.Step.cmp_z _ _ _ _ q158) (Tropic.Mag.twoMark q9 q40)
         have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q39) _ (Tropic.Mag.plus _ _ _ _ q157 _ q159)
         have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 24 q31 43 rfl rfl) q156 q15 _ q160 (@Tropic.checked q9 q38 _ 43 rfl rfl)
         have q172 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q9 q38 _ (@Tropic.Lin.radd q9 q38 q35 _ (@Tropic.spot_intro q9 q38 29 q35 43 rfl rfl) q6 _ (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) q34 _
           (@Tropic.spot_intro q9 q38 30 q34 43 rfl rfl) (@Tropic.Op.subRow q9 q34 q6)) _ (@Tropic.Lin.radd q9 q38 q27 _ (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) q25 _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) q6 _
           (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) (@Tropic.Op.subRow q9 q6 q25)))
         have q176 := fun (q174 : ¬Tropic.Good q9 true false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q9 true true q20) (Tropic.Op.ltNot q9 q67 q20) (Slot.t_pos q5) (Tropic.Step.sign_cover _ _ q174)
         have q179 := fun (q177 : ¬Tropic.Good q9 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q67 q22) (HB.ell_pos q21) (Tropic.Step.sign_cover _ _ q177)
         have q180 := Tropic.Step.prod_sign q9 q20 q22 q23 rfl false false (Classical.byContradiction q176) (Classical.byContradiction q179)
         have q182 := Tropic.Lin.ofZero _ _ true q36 _ (@Tropic.Lin.rzNeg q9 q38 _ (@Tropic.Lin.radd q9 q38 _ _ (@Tropic.spot_intro q9 q38 31 _ 43 rfl rfl) q37 _ (@Tropic.spot_intro q9 q38 32 q37 43 rfl rfl) q36 _
           (Tropic.spot_intro q9 q38 33 q36 43 rfl rfl) (@Tropic.Op.subRow q9 q36 q37)))
         have q185 := fun (q183 : ¬Tropic.Good q9 true false q24) => @Iff.mp (0 < q37) (¬Tropic.Good q9 true true q37) (Tropic.Op.ltNot q9 q67 q37) (HB.a_pos q21) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q37 q24 rfl _ _)
           (@Tropic.Step.sign_cover q9 q24 q183))
         have q186 := Iff.mp (Tropic.Step.inv_good q9 q37 q24 rfl true false) (Classical.byContradiction q185)
         have q187 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q9 q38 32 q37 43 rfl rfl) q186
         have q190 := fun (q188 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q36 q37)) => Iff.mp (Tropic.Op.ltNot q9 q37 q36) (HB.lt q21) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q36 q37) (@Tropic.Step.sign_cover q9 _ q188))
         have q191 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (@Tropic.spot_intro q9 q38 31 _ 43 rfl rfl) (Classical.byContradiction q190)
         have q192 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 32)) q187 (Tropic.Pack.spot (Nat.pow 43 31)) q191
         have q194 := fun (q181 : ¬Tropic.Good q9 true false q36) => Tropic.Lin.finish q9 q38 true q36 false (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.spot_intro q9 q38 33 q36 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 31)) (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32))
           (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Lin.plus _ _ _ _ _ q182 _ q192) 0 (@Tropic.checked q9 q38 _ 43 rfl rfl) q181
         have q195 := Iff.mpr (@Tropic.Step.inv_good q9 q36 _ rfl _ _) (Classical.byContradiction q194)
         have q196 := Tropic.Step.prod_sign q9 q23 (Tropic.Op.inv q9 q36) q34 (Tropic.Op.divRow q9 q23 q36) false false q180 q195
         have q197 := fun (q173 : Tropic.Promo q9 false q27 q34) => Tropic.Step.promo_sign _ _ _ _ q173 q196
         have q198 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q38 30 q34 43 rfl rfl) q197
         have q199 := Tropic.Lin.plus _ _ _ _ _ q172 (Tropic.Pack.spot (Nat.pow 43 30)) q198
         have q200 := @Iff.mp _ (Tropic.Good q9 true true q35) (Tropic.Op.leSub q9 q34 q6) (@And.left _ _ (@Slot.nu_bounds q5))
         have q201 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q9 q38 29 q35 43 rfl rfl) q200
         have q214 := Tropic.checked q9 q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 43 16))))))))) 43 rfl rfl
         have q219 := fun (q1 : ¬Scale.Mod q4 q7) => have q45 := (fun (q43 : Tropic.Good q9 false false q17) => Tropic.Step.cmp_z q9 q29 q7 q12 q1 (@Tropic.Step.prod_left q9 _ q6 q7 rfl (@Tropic.Step.prod_left q9 q17 q19 _
           (@Tropic.Op.divRow q9 q17 q18) q43)) :); have q46 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q38 2 q16 43 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro q9 q38 4 q17 43 rfl rfl) rfl q45 :); have q47 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.times _ _ _ _ q41 2) _ (Tropic.Mag.ofUnit _ _ q40 _ q46) :); have q50 := (fun (q48 : Tropic.Good q9 false false (q17 / q18)) => Tropic.Step.cmp_z q9 q29 q7 q12 q1 (@Tropic.Step.prod_left q9 _ q6 q7 rfl q48) :);
           have q51 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q38 4 q17 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 5 q19 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 6 _ 43 rfl rfl) (Tropic.Op.divRow q9 q17 q18) q50 :);
           have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q51) _ (@Tropic.Mag.ofUnit q9 q38 q40 _ (@Tropic.Mag.ofMul q9 q38 _ _ (@Tropic.spot_intro q9 q38 6 _ 43 rfl rfl) q6 _
           (@Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) q7 _ (@Tropic.spot_intro q9 q38 1 q7 43 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q29 q7 q12 q1))) :); have q55 := (fun (q53 : Tropic.Good q9 false false q16) =>
           Tropic.Step.cmp_z q9 q29 q7 q12 q1 (@Tropic.Step.prod_left q9 _ q6 q7 rfl (@Tropic.Step.prod_left q9 q17 q19 _ (Tropic.Op.divRow q9 q17 q18) (@Tropic.Step.prod_left q9 q16 _ q17 rfl q53))) :);
           have q60 := (Tropic.Step.prod_nz q9 q16 q19 (q16 / q18) (Tropic.Op.divRow q9 q16 q18) q55 q59 :); have q61 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q38 2 q16 43 rfl rfl) _ _
           (Tropic.spot_intro q9 q38 5 q19 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q38 8 _ 43 rfl rfl) (Tropic.Op.divRow q9 q16 q18) q60 :); have q62 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q61) :);
           have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q38 8 _ 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) (@load_steps plain z qi1 t) q60 (Tropic.Mag.rightMark _ _ _ _ q64) :);
           have q80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q65) _ q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q52) _ q80 :); have q84 := (fun (q82 : Tropic.Good q9 false false
           (HPrime.log t.p)) => Tropic.Step.cmp_z q9 q29 q7 q12 q1 (@Tropic.Step.prod_left q9 _ q6 q7 rfl (@Tropic.Step.prod_left q9 q17 q19 _ (Tropic.Op.divRow q9 q17 q18) (@Tropic.Step.prod_right q9 q16 _ q17 rfl q82))) :);
           have q86 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 _) (@has plain z _ t)) q84 q85 :); have q88 := (Tropic.Mag.plus _ _ _ _ q86 _
           (Tropic.Mag.times _ _ _ _ q87 2) :); have q95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q38 q40 _ (@Tropic.Mag.ofMul q9 q38 _ _ (@Tropic.spot_intro q9 q38 6 _ 43 rfl rfl) q6 _
           (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) q7 _ (Tropic.spot_intro q9 q38 1 q7 43 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q29 q7 q12 q1))) _ q62 :); have q96 := (Tropic.Mag.plus _ _ _ _ q95 _ (@Tropic.Mag.plus q9 q38 q40 _ q65 _
           (Tropic.Mag.ofUnit _ _ q40 _ q73)) :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q38 q40 _ (Tropic.Mag.times _ _ _ _ q41 2) _ (@Tropic.Mag.plus q9 q38 q40 _ (Tropic.Mag.ofUnit _ _ q40 _ q46) _
           (Tropic.Mag.ofUnit _ _ q40 _ q51))) _ q96 :); have q100 := (fun (q98 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z q9 q29 q7 q12 q1 (@Tropic.Step.prod_right q9 _ q6 q7 rfl q98) :); have q163 := (fun
           (q94 : Tropic.Cmp q9 q90 q6 q25) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) q94 q100 (Tropic.Mag.twoMark q9 q40) :);
           have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q114) _ (Tropic.Mag.plus _ _ _ _ q123 _ q134) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q38 q40 _ (@Tropic.Mag.plus q9 q38 q40 _
           (Tropic.Mag.ofUnit _ _ q40 _ q78) _ q86) _ (@Tropic.Mag.plus q9 q38 q40 _ (Tropic.Mag.times _ _ _ _ q87 2) _ (Tropic.Mag.times _ _ _ _ q91 2))) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 1 q7 43 rfl rfl) q1 q15 _ (Tropic.Mag.plus _ _ _ _ q97 _ q136) (@Tropic.checked q9 q38 _ 43 rfl rfl) :); have q144 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q137 q139) q143 :); have q155 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q149) q154 :); have q162 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q161)
           (@Tropic.Mag.forceOut q9 q38 q40 q31 q12 _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) q30 _ (Tropic.spot_intro q9 q38 22 q30 43 rfl rfl) q151 q15 _ q153 (@Tropic.checked q9 q38 _ 43 rfl rfl)) :);
           (Tropic.Mag.finish _ _ q162 :) :); have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) q163 :); have q168 := (fun (q92 : ¬Tropic.Cmp q9 q90 q6 q27) =>
           have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) q92 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q164 (Tropic.Pack.spot (Nat.pow 43 16)) q165 :);
           (Tropic.Lin.finish q9 q38 false q6 false (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
           (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q166) 0
           (@Tropic.checked q9 q38 _ 43 rfl rfl) q100 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 7 q6 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) (Classical.byContradiction q168) q100
           (Tropic.Mag.twoMark q9 q40) :); have q170 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q91 2) _ q169 :); have q207 := (fun (q204 : Tropic.Good q9 true false q27) => have q205 := (Tropic.Step.sign_zero _ _ q204
           (@Iff.mp _ _ (@Tropic.Op.leSub q9 q6 q25) (@And.right _ _ (@Slot.nu_bounds q5))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168) q100 q205 :) :); have q209 := (fun (q171 : ¬Tropic.Cmp q9 q90 q27 q25) =>
           have q202 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) q171 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29))) q201 (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 43 13))) q202 :); (Tropic.Lin.finish q9 q38 true q27 false (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29)) (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))))) (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q203) 0 (@Tropic.checked q9 q38 _ 43 rfl rfl) q207 :) :); have q210 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q168) q100 :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q38 16 q27 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 13 q25 43 rfl rfl) (Classical.byContradiction q209) q210
           (Tropic.Mag.twoMark q9 q40) :); have q212 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q38 q40 _ q114 _ q123) _ (Tropic.Mag.plus _ _ _ _ q134 _ q211) :); have q213 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q88 _ q170) _ q212 :); have q215 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) _ _ (Tropic.spot_intro q9 q38 1 q7 43 rfl rfl) q1 q15 _
           (Tropic.Mag.plus _ _ _ _ q81 _ q213) q214 :); have q216 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q215 q139) q143 :); have q217 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q216 q149) q154 :);
           have q218 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q217 q161) (@Tropic.Mag.forceOut q9 q38 q40 q31 q12 _ (Tropic.spot_intro q9 q38 0 q12 43 rfl rfl) q30 _
           (Tropic.spot_intro q9 q38 22 q30 43 rfl rfl) q151 q15 _ q153 (@Tropic.checked q9 q38 _ 43 rfl rfl)) :); (Tropic.Mag.finish _ _ q218 :)
         exact Classical.byContradiction q219))
    exact (show ∀ μ ν : a.I → z.G.R, Legal μ → Legal ν →
      Legal (fun i => (z.B * μ i - ν i) * t.weight a i) by intros; (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_sub J)
                                                                      (Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Params.B z.toParams) J)) (Plot.app (‹Legal p4_4› J) ‹Plot x›))) (Plot.app (‹Legal p4_5› J) ‹Plot x›))) (Plot.app
        (legal_weight t a J) ‹Plot x›)))
      _ _ (t.legal_out_mu a) nu

omit [z.G.Small a.I] in
lemma row_gated (i) :
    t.row a (t.gated t.s) i =
      (t.P a (t.out a i) .canon i).comp
        ((t.lane _ .canon t.B).comp ((t.tilt (t.out a i)).comp (t.trim (a.atTime i)))) := by
  rw [row, gated, ← Hom.comp_assoc, t.trim_lane, Hom.comp_assoc,
    ← Hom.comp_assoc (t.trim _), t.trim_lane, Hom.comp_assoc, t.trim_tilt]

lemma gated_zero {i j : a.I} (h : hval i ≤ hval j) (x : t.Can.El ⊤) :
    (t.row a (t.gated t.s) i).comp (t.P a t.s .canon j) x = 0 ↔
      ((t.P a (t.out a i) .canon i).comp (t.P a _ .canon j))
        (t.tilt (t.out a i) (t.trim (a.atTime i) x)) = 0 := by
  have lt : t.out a i ≤ t.s := t.cut_le _
  rw [t.row_gated, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc, t.trim_lane,
    ← Hom.comp_assoc (t.tilt _), t.tilt_proj lt]
  simp only [Hom.comp_apply]
  apply t.B_diag (t.live.mono lt) z.valid_canon a
  intro k hk
  rw [← Hom.comp_apply, t.P_zero a (t.live.mono lt) z.valid_canon (hk.trans_le h).ne]
  simp

lemma fee_lower : t.cost a ≤ t.fee a := by
  rw [cost_sum, fee, t.scan_rank]
  refine le_trans ?_ (le_rank_pi (m := t.P a t.s .canon)
    (by exact fun I => legal_spot t a I) (by exact fun I => Plot.app (legal_row t a I) (legal_auto (gated t t.s) I)) (by exact fun I => Plot.app (Plot.app (legal_P t a I) (legal_auto t.s I)) (legal_auto Mode.canon I)) (fun i j h => ?_))
  swap
  · ext x
    simp only [Hom.zero_apply, t.gated_zero a h.le,
      t.P_zero a (t.cut_live _) z.valid_canon h.ne]
  refine Scale.sum_mono (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (Plot.app (legal_can t J) (Plot.app (legal_out t a J) ‹Plot x›))) (Plot.app (Plot.app (legal_y t J) (Plot.app
                              (legal_out t a J) ‹Plot x›)) (legal_auto Mode.canon J))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (Plot.app (legal_can t J) (Plot.app (legal_out t a J) ‹Plot x›))) (Plot.app
    (Plot.app (legal_y t J) (Plot.app (legal_out t a J) ‹Plot x›)) (legal_auto Mode.canon J))) (Plot.app (Plot.app (legal_y t J) (Plot.app (legal_out t a J) ‹Plot x›)) (legal_auto Mode.canon J))) (Plot.app (Plot.app (Plot.app
    (legal_P t a J) (Plot.app (legal_out t a J) ‹Plot x›)) (legal_auto Mode.canon J)) ‹Plot x›)) (Plot.app (legal_walk t J) (Plot.app (legal_out t a J) ‹Plot x›))))
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Hom.legal_rank J) (legal_auto (Y t t.s Mode.canon) J)) (Plot.app (legal_spot t a J) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
    (Hom.legal_comp J) (legal_auto (Y t t.s Mode.canon) J)) (legal_auto (Y t t.s Mode.canon) J)) (Plot.app (legal_spot t a J) ‹Plot x›)) (Plot.app (Plot.app (legal_row t a J) (legal_auto (gated t t.s) J)) ‹Plot x›)) (Plot.app (Plot.app
    (Plot.app (legal_P t a J) (legal_auto t.s J)) (legal_auto Mode.canon J)) ‹Plot x›))) (fun i => (t.tilt_proj_rank (t.cut_le _) _).trans ?_)
  rw [← t.row_rank a _ _ (t.trim_tilt _)]
  apply le_of_eq
  suffices (t.row a (t.tilt t.s) i).ker =
      ((t.row a (t.gated t.s) i).comp (t.P a t.s .canon i)).ker by
    apply add_left_cancel (a := (t.row a (t.tilt t.s) i).ker.dim)
    rw [ker_rank, this, ker_rank]
  ext
  rw [Hom.mem_ker, Hom.mem_ker, t.gated_zero a le_rfl,
    t.P_idem a (t.cut_live _) z.valid_canon, row, ← Hom.comp_assoc,
    t.trim_lane, Hom.comp_assoc, t.trim_tilt]
  simp only [Hom.comp_apply]
