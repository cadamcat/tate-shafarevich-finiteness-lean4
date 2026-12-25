-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Dials

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

abbrev pound := SlackS 692000000

variable {A B : NSA.Obj.{0}}

private theorem nn (x : ℝˢ) :
    0 ≤ hlog (max 1 x) ∧ hlog (max 1 x) ≤ max 1 x := by
  (suffices q0 : ∀ (x : ℝ), 0 ≤ Real.log (max 1 x) ∧ Real.log (max 1 x) ≤ max 1 x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q15 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 1 x) _ (@Transfer.Prog.models_push q1 _ _ _ _ x _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ _)) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max 1 x) _ (fun i => max 1 (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (max 1 x)) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (max 1 x)) _ (fun i => Real.log (max 1 (q2 i))) q4 q7 :);
        have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog (max 1 x)) _ (fun i => Real.log (max 1 (q2 i)))
        (@Transfer.Prog.models_empty q1) q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (max 1 x) _ (fun i => max 1 (q2 i)) q10 q5 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :);
        have q14 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q9 q12) (fun (q13 : ShelfModel.Sample) => q0 (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q15 :)
      exact Transfer.doneClose _ _ q17); clear x; intro x)
  exact ⟨Real.log_nonneg (le_max_left ..), Real.log_le_self (by positivity)⟩

def Fits (A : NSA.Obj.{0}) := pound.Mod (hlog (max 1 (hcard A : ℝˢ)))

theorem Fits.prod (a : Fits A) (b : Fits B) : Fits (A ×ᵢ B) := by
  have : hlog (max 1 (hcard (A ×ᵢ B) : ℝˢ)) ≤
      hlog (max 1 (hcard A : ℝˢ)) + hlog (max 1 (hcard B : ℝˢ)) := by
    (suffices q0 : ∀ {A B : Type}, Real.log (max 1 (Nat.cast (Nat.card (A × B)))) ≤ Real.log (max 1 (Nat.cast (Nat.card A))) + Real.log (max 1 (Nat.cast (Nat.card B))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := fixed ℝ
        let q7 : (Hy ℝ) := hnatCast (hcard (ProdObj A B))
        let q8 := max 1 q7
        have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ProdObj A B))
        let q22 : (NSA.Obj.El q6) := max 1 (hnatCast (hcard A))
        let q23 := hlog q22
        let q24 : (NSA.Obj.El q6) := max 1 (hnatCast (hcard B))
        let q25 := hlog q24
        have q26 := @instMaxHy._proof_1 ℝ Real.instMax 1 (hnatCast (hcard A))
        have q34 := @instMaxHy._proof_1 ℝ Real.instMax 1 (hnatCast (hcard B))
        have q53 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q51 := (fun (q2 : ShelfModel.Sample → Type)
          (q3 : Rep q1 A q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q11 :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
          (hcard A)) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 i))) q9 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q22 _ (fun i =>
          max 1 (Nat.cast (Nat.card (q2 i)))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q26 _ q30) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q22) _ q31 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q23 _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q2 i))))) (@Transfer.Prog.models_empty q1) q32 :); have q49 := (fun (q4 : ShelfModel.Sample → Type)
          (q5 : Rep q1 B q4) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 q11 q5 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj A B) _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1
          (ProdObj A B)) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (ProdObj A B)) _ (fun i => Nat.card (q2 i × q4 i)) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q6 _ q7 _ (fun i => Nat.cast (Nat.card (q2 i × q4 i))) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q16) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 1 q7) _ q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => max 1 (Nat.cast (Nat.card (q2 i × q4 i)))) (@Transfer.Prog.models_empty q1) q18 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
          (hlog._proof_1 q8) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q8) _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q2 i × q4 i))))) (@Transfer.Prog.models_empty q1) q20 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
          (hcard B)) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hnatCast (hcard B)) _ (fun i => Nat.cast (Nat.card (q4 i))) q9 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q24 _ (fun i =>
          max 1 (Nat.cast (Nat.card (q4 i)))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q39) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q24) _ q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q25 _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q4 i))))) q33 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q23 q25) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (q23 + q25) _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q2 i)))) + Real.log (max 1 (Nat.cast (Nat.card
          (q4 i))))) q21 q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :); have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 q46) (q4 q46) :); (Transfer.doneBase q1 _
          (Transfer.finish _ _ q45 q47) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :)
        exact Transfer.doneClose _ _ q53); clear A B prod a b; intro A B)
    rw [Nat.card_prod, Nat.cast_mul, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
      (mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (by positivity))
  unfold Fits at *
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (max 1 (hnatCast (hcard (ProdObj A B))))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 692000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
   let q12 := Tropic.Step.two q5
   have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 3 (hlog (max 1
     (hnatCast (hcard A)))) 11 rfl rfl
   have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 2 (hlog (max 1
     (hnatCast (hcard B)))) 11 rfl rfl
   have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 4 (hlog (max 1
     (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) 11 rfl rfl
   have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B))))
   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q17
   have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 5
     (Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B))))) 11 rfl rfl
   have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) (@Tropic.Op.leSub q5 q2 _) this
   have q34 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 0 q9 11 rfl rfl
   have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) 1 q2 11 rfl rfl
   have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast
     (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q40 := fun (q1 : ¬Scale.Mod pound q2) => have q22 := (fun (q19 : Tropic.Cmp q5 q12 q2 (hlog (max 1 (hnatCast (hcard A))))) => have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ _ _ q13 q9 _
     (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl) a (@Tropic.Step.cmp_link q5 q12 q2 _ q19 (@Tropic.Step.cmp_z q5 _ q2 q9 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q12 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q13 q19 (@Tropic.Step.cmp_z q5 _ q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q9 11 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) q1 q10 _ q20 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q21 :) :); have q23 := (Tropic.Lin.plus q5
     ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hlog (max 1 (hnatCast (hcard A)))) (Tropic.fork q5 4
     (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))))) }) true q2 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Lin.ofZero _ _ true q2 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q22) :); have q30 := (fun
     (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@nn _)) q27 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1 q28 :) :); have q32 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (hlog (max 1
     (hnatCast (hcard B))))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 q25) :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3
     (fun h => hlog (max 1 (hnatCast (hcard A)))) (Tropic.fork q5 4 (fun h => hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hlog (max 1 (hnatCast (hcard A))) + hlog (max 1 (hnatCast
     (hcard B)))))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q30 :) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1) :);
     have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q34 b q33 (Tropic.Mag.rootMark q5 (Scale.v pound)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q35 _ (@Tropic.Mag.weak q5 _ _ q12 q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q14
     (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q37 q1 q10 _ q36 q38 :); (Tropic.Mag.finish _ _ q39 :)
   exact Classical.byContradiction q40)

theorem Fits.arr [fin : HFinite A] (b : Fits B) (m : pound.Mod (hcard A)) : Fits (A ⟶ᵢ B) := by
  have : hlog (max 1 (hcard (A ⟶ᵢ B) : ℝˢ)) ≤
      hcard A * hlog (max 1 (hcard B : ℝˢ)) := by
    (suffices q0 : ∀ {A : Type} [fin : Finite A] {B : Type}, Real.log (max 1 (Nat.cast (Nat.card (A → B)))) ≤ Nat.cast (Nat.card A) * Real.log (max 1 (Nat.cast (Nat.card B))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := fixed ℝ
        let q10 : (Hy ℝ) := hnatCast (hcard (Arr A B))
        let q11 := max 1 q10
        have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Arr A B))
        let q25 : (NSA.Obj.El q9) := max 1 (hnatCast (hcard B))
        let q26 := hlog q25
        have q27 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard A)) q26
        have q32 := @instMaxHy._proof_1 ℝ Real.instMax 1 (hnatCast (hcard B))
        have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q48 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 1 _
          (fun i => 1) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 1) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q5.run i))
          (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q14 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i =>
          Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q30 :); have q46 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage B q7) =>
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q7 q14 q8 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (Arr A B) _ (fun i => q2 (q5.run i) → q7 i) (@Transfer.Prog.models_empty q5.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Arr A B)) _ q17 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Arr A B)) _ (fun i => Nat.card (q2 (q5.run i) → q7 i)) (@Transfer.Prog.models_empty q5.stage) q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ q10 _ (fun i => Nat.cast (Nat.card (q2 (q5.run i) → q7 i))) q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q19) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 1 q10) _ q20 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q11 _ (fun i => max 1 (Nat.cast (Nat.card (q2 (q5.run i) → q7 i)))) (@Transfer.Prog.models_empty q5.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
          (hlog._proof_1 q11) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hlog q11) _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q2 (q5.run i) → q7 i))))) (@Transfer.Prog.models_empty q5.stage) q23 :);
          have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q33 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q7 i)) (@Transfer.Prog.models_empty q5.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast (hcard B)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (hcard B)) _ (fun i => Nat.cast (Nat.card (q7 i))) q12 q36 :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q25 _ (fun i => max 1 (Nat.cast (Nat.card (q7 i)))) (@Transfer.Prog.models_empty q5.stage) (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q37) :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q25) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q26 _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q7 i))))) q31 q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (hcard A) * q26) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i))) * Real.log (max 1 (Nat.cast (Nat.card (q7 i))))) q24
          (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q40) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q41 :); have q44 := (fun (q43 : ShelfModel.Sample) => @q0 _ (q6 q43) (q7 q43) :); (Transfer.doneBase q5.stage _
          (Transfer.finish _ _ q42 q44) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q46 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q48 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q49 :)
        exact Transfer.doneClose _ _ q51); clear A B arr fin b m; intro A fin B)
    rw [Nat.card_fun, Nat.cast_pow, ←Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact max_le (one_le_pow₀ (le_max_left ..))
      (pow_le_pow_left₀ (by positivity) (le_max_right ..) _)
  unfold Fits at *
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (max 1 (hnatCast (hcard (Arr A B))))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 692000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
   have q11 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) 0 q9 13 rfl rfl
   have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
   have q15 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) 4 (hnatCast (hcard A) * hlog (max 1 (hnatCast
     (hcard B)))) 13 rfl rfl
   have q16 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) 5 (Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1
     (hnatCast (hcard B))))) 13 rfl rfl
   have q17 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) (@Tropic.Op.leSub q5 q2 _) this
   have q29 := Tropic.Mag.ofUnit q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) (Scale.v pound) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))) q12
   have q38 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) 1 q2 13 rfl rfl
   have q39 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A))
     (Tropic.fork q5 4 (fun h => hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
   have q41 := fun (q1 : ¬Scale.Mod pound q2) => have q23 := (fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@nn _)) q20 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1 q21 :) :);
     have q25 := (fun (q14 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B))))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q14) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _
     (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q18 :); (Tropic.Lin.finish q5
     ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => hlog (max 1 (hnatCast (hcard B))))) (Tropic.fork q5 3 (fun h => hnatCast (hcard A)) (Tropic.fork q5 4 (fun h => hnatCast
     (hcard A) * hlog (max 1 (hnatCast (hcard B)))) fun h => Tropic.Op.sub q5 q2 (hnatCast (hcard A) * hlog (max 1 (hnatCast (hcard B)))))) }) true q2 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q19 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q23 :) :); have q27 := (fun (q13 : Tropic.Good q5 false false (hlog (max 1 (hnatCast (hcard B))))) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1) (@Tropic.Step.prod_right q5 _ _ _ rfl q13) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 2 _ 13 rfl rfl) _ _ q11 b q27 (Tropic.Mag.rootMark q5 (Scale.v pound)) :); have q32 := (fun (q30 : Tropic.Good q5 false false (hnatCast (hcard A))) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1) (@Tropic.Step.prod_left q5 _ _ _ rfl q30) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) _ _ q11 m q32
     (Tropic.Mag.rootMark q5 (Scale.v pound)) :); have q34 := (Tropic.Mag.ofUnit _ _ (Scale.v pound) _ (@Tropic.Mag.ofMul q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 2 _ 13 rfl rfl) _ _ q15 rfl
     (@Tropic.Step.cmp_link q5 _ q2 _ (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1))) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 13 rfl rfl) _ _ q15
     (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v pound)) :); have q36 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q35) :);
     have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q28) _ q36 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q38 q1 q10 _ q37 q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

theorem Fits.of (m : pound.Mod (hcard A)) : Fits A := by unfold Fits; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 : (NSA.Obj.El (fixed ℝ)) := max 1 (hnatCast (hcard A))
                                                                       let q3 := hlog q2
                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                       let q7 := Slack 692000000
                                                                       have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _
                                                                         (@Slack_growth _)) (Tropic.Step.of_zero q6 q7 true q4)
                                                                       let q10 := Tropic.Step.one q6
                                                                       have q11 := Tropic.Step.cmp_link q6 (Scale.v pound) q7 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                                       let q13 := Tropic.Step.two q6
                                                                       let q14 := Tropic.Op.sub q6 q2 q10
                                                                       let q15 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q10) (Tropic.fork q6 1 (fun h => q3) fun h => hnatCast (hcard A)))
                                                                                                          (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => q2) (Tropic.fork q6 5 (fun h => Tropic.Op.sub q6 q2 (hnatCast (hcard A)))
                                                                         fun h => Tropic.Op.sub q6 q3 q2)) }
                                                                       have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q6 q15 4 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q10)
                                                                       have q17 := Tropic.spot_intro q6 q15 2 (hnatCast (hcard A)) 11 rfl rfl
                                                                       have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q15 5 _ 11 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q6 q15 4 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 (hnatCast
                                                                         (hcard A)))
                                                                       have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q18
                                                                       have q22 := fun (q20 : ¬Tropic.Good q6 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q20)
                                                                       have q23 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) (Classical.byContradiction q22)
                                                                       have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q19) (Tropic.Pack.spot (Nat.pow 11 0)) q23
                                                                       have q26 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q6 q15 _ q16 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 6 _ 11 rfl rfl) q2 _
                                                                         (Tropic.spot_intro q6 q15 4 q2 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl) (@Tropic.Op.subRow q6 q3 q2)))
                                                                       have q33 := Tropic.spot_intro q6 q15 6 (Tropic.Op.sub q6 q3 q2) 11 rfl rfl
                                                                       have q34 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 q2)) (Tropic.Op.leSub q6 q3 q2) (@And.right _ _ (@nn _))
                                                                       have q56 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                                       have q58 := fun (q1 : ¬Scale.Mod pound q3) => have q29 := (fun (q27 : Tropic.Cmp q6 q13 q3 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q15 _ _ q10 _
                                                                         (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q6 q15 _ q13 q3 _
                                                                         (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) q27 (@Tropic.Step.cmp_z q6 _ q3 q10 q1) (@Tropic.Mag.twoMark q6 _))
                                                                         (@Tropic.checked q6 q15 _ 11 rfl rfl)) :); have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) q29 :);
                                                                         have q31 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q30 :); have q39 := (fun (q36 : Tropic.Good q6 true true q3) =>
                                                                         have q37 := (Tropic.Step.sign_zero q6 q3 (@And.left _ _ (@nn _)) q36 :); (Tropic.Step.cmp_z q6 (Scale.v pound) q3 q10 q1 q37 :) :); have q41 := (fun
                                                                         (q25 : ¬Tropic.Cmp q6 q13 q3 q14) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) q25 :);
                                                                         have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                                                         (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q33 q34) :); (Tropic.Lin.finish q6 q15 true q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl)
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q35) 0 (@Tropic.checked q6 q15 _ 11 rfl rfl) q39 :) :);
                                                                         have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q6 (Scale.v pound) q3 q10 q1) :); have q43 := (Tropic.Op.maxComp q6 q10
                                                                         (hnatCast (hcard A)) q42 :); have q44 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q2 (hnatCast (hcard A))) true q43 :); have q45 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _
                                                                         (@Tropic.spot_intro q6 q15 5 _ 11 rfl rfl) q44 :); have q50 := (fun (q47 : Tropic.Good q6 true true q14) => have q48 := (Tropic.Step.sign_zero _ q14
                                                                         (Tropic.Op.maxX q6 q10 (hnatCast (hcard A))) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q6
                                                                         (Scale.v pound) q3 q10 q1) q48 :) :); have q52 := (fun (q12 : ¬Tropic.Cmp q6 q13 q14 (hnatCast (hcard A))) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q45 :);
                                                                         (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q46) 0 (@Tropic.checked q6 q15 _ 11 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q52) q42 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) m q53 (Tropic.Mag.rootMark q6
                                                                         (Scale.v pound)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q6 q15 _ _ (@Tropic.Mag.weak q6 q15 _ q13 q3 _
                                                                         (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z q6
                                                                         (Scale.v pound) q3 q10 q1) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q15 _ q13 q14 _ (Tropic.spot_intro q6 q15 3 q14 11 rfl rfl) _ _ q17
                                                                         (Classical.byContradiction q52) q42 (@Tropic.Mag.twoMark q6 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q10 11 rfl rfl) _ _
                                                                         (Tropic.spot_intro q6 q15 1 q3 11 rfl rfl) q1 q11 _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
                                                                       exact Classical.byContradiction q58)

theorem Fits.cloud (a : Fits A) : (hcard A : ℝˢ) ≤ Cloud 685000000 := by
  have : hlog (max 1 (hcard A : ℝˢ)) ≤ Slack 685000000 := by
    unfold Fits at a; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := hlog (max 1 (hnatCast (hcard A)))
                       let q3 := Slack 685000000
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Slack 692000000
                       have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _ (@Slack_growth _))
                         (Tropic.Step.of_zero q6 q7 true q4)
                       let q10 := Tropic.Step.one q6
                       have q11 := Tropic.Step.cmp_link q6 (Scale.v pound) q7 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                       let q13 := Tropic.Step.two q6
                       let q14 := Tropic.Step.cost q6 (Scale.v pound)
                       have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q14) fun h => q10) (Tropic.fork q6 2 (fun h => Scale.v pound) fun h => q3)) (Tropic.fork q6 5
                         (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q3) (Tropic.fork q6 6 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v pound))) }
                       have q17 := Tropic.spot_intro q6 q16 5 (Tropic.Op.sub q6 q2 q3) 11 rfl rfl
                       have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl) (Tropic.Op.subRow q6 q2 q3)
                       have q19 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q18)
                       have q28 := @Nat.le_of_ble_eq_true (Nat.succ 685000000) 692000000 rfl
                       have q29 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q3 q10) (@Iff.refl _) (Slack_gap q28)
                       have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl)
                       have q32 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q31)
                       have q33 := Tropic.spot_intro q6 q16 2 (Scale.v pound) 11 rfl rfl
                       have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q3 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                       have q36 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q31)
                       have q39 := fun (q37 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                       have q48 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 6 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) 1 2
                         (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 7 _ 11 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro q6 q16 6 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                       have q49 := Tropic.spot_intro q6 q16 7 (Tropic.Op.sub q6 2 (Scale.v pound)) 11 rfl rfl
                       have q50 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v pound))) (Tropic.Op.leSub q6 2 (Scale.v pound)) (Scale.two_le (SlackS 692000000))
                       have q53 := fun (q47 : ¬Tropic.Promo q6 true q10 (Scale.v pound)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q47)
                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q49 q50) :);
                         (Tropic.Lin.finish q6 q16 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                            (Tropic.Lin.plus _ _ _ _ _ q48 _ q51) 1 (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                       have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
                       have q55 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q13 _ _ q54 q11) (Tropic.Mag.rootMark q6 q7)
                       have q60 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl
                       have q62 := fun (q1 : ¬q2 ≤ q3) => have q23 := (fun (q21 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 _ q21)) :);
                         have q24 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q17 (Classical.byContradiction q23) :); have q27 := (fun (q12 : ¬Tropic.Cmp q6 q13 q3 q2) => have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                         (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl) q12 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q20 (Tropic.Pack.spot (Nat.pow 11 5)) q24 :);
                         (Tropic.Lin.finish q6 q16 true q3 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 5))))
                         (Tropic.Lin.plus _ _ _ _ _ q19 _ q25) 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q3) (@And.left _ _ (@Slack_growth _))) :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl)
                         (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q6 (Q 509999999)) :); have q45 := (fun (q34 : Tropic.Cmp q6 q13 q14 q10) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q6 q16 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) q34 q39 (Tropic.Mag.twoMark q6 (Q 509999999)) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q6 q16 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q6 q16 _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl) _ _
                         (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) a q30 q41 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q35 q11 _
                         (Tropic.Mag.plus _ _ _ _ q42 _ q43) (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q16 0 q14 11 rfl rfl) _ _ q33
                         (Tropic.Step.cost_ub _ _ q45) q39 (Tropic.Mag.twoMark q6 q7) :); have q56 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q46 _ q55) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _
                         (Tropic.spot_intro q6 q16 0 q14 11 rfl rfl) _ q56 (@Tropic.checked q6 q16 _ 11 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl) _ _
                         (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) a q30 q57 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 4 q2 11 rfl rfl)
                         (Classical.byContradiction q27) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q6 q7) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q10 11 rfl rfl) _ _
                         (Tropic.spot_intro q6 q16 3 q3 11 rfl rfl) q29 q11 _ (Tropic.Mag.plus _ _ _ _ q58 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
                       exact Classical.byContradiction q62)
  unfold Cloud
  apply le_trans (le_max_right 1 _)
  (suffices q0 : ∀ {x4 : Type}, ∀ (capture : ℝ), (Real.log (max 1 (Nat.cast (Nat.card x4))) ≤ capture) → @LE.le ℝ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE (@max ℝ
     (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) 1 (Nat.cast (Nat.card x4))) (Real.exp capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      let q7 := Slack 685000000
      let q8 : (Hy ℝ) := hnatCast (hcard A)
      let q9 := max 1 q8
      have q41 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q39 := (fun (q2 : ShelfModel.Sample → Type)
        (q3 : Rep q1 A q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q11 :);
        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
        (hcard A)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (Nat.card (q2 i))) q10 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 1 q8) _ q15 :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q9 _ (fun i => max 1 (Nat.cast (Nat.card (q2 i)))) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q9) _ q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hlog q9) _ (fun i => Real.log (max 1 (Nat.cast (Nat.card (q2 i))))) (@Transfer.Prog.models_empty q1) q18 :); have q37 := (fun (q4 : ShelfModel.Sample → ℝ)
        (q5 : Rep q1 q7 q4) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ q4 q19 q5 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q36 := (fun (q22 : Reidx q1)
        (q23 : ∀ (i : ShelfModel.Sample), Real.log (max 1 (Nat.cast (Nat.card (q2 (q22.run i))))) ≤ q4 (q22.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q22.stage)
        (@Transfer.tr_std q22.stage ℝ 1) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (hcard._proof_1 A) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx q1 _ _ A q2 q3 q22))) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q8 _ (fun i => Nat.cast (Nat.card (q2 (q22.run i)))) q24 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℝ SemilatticeSup.toMax 1 q8) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (max 1 q8) _ (fun i => max 1 (Nat.cast (Nat.card (q2 (q22.run i)))))
        (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ q7 _ (fun i => q4 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q5 q22) :);
        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q7) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (hexp q7) _ (fun i => Real.exp (q4 (q22.run i))) q29 q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :); have q35 := (Transfer.finish _ _ q33 (fun (q34 : ShelfModel.Sample) => q0 _ (q23 q34)) :); (Transfer.doneBase q22.stage _ q35 :) :);
        (Transfer.dischargeProof _ _ _ this _ q21 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :)
      exact Transfer.doneClose _ _ q41); clear A cloud a this; intro A capture this)
  exact (Real.log_le_iff_le_exp (by positivity)).mp this

theorem Fits.test [HFinite A] (a : Fits A) : Testable A := by
  rw [testable_iff_card]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (hcard A)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
   let q9 := Cloud 685000000
   have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 2 (Tropic.Step.cost q5 q9) 9 rfl rfl
   have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
   have q12 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
   have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q10 q12)
   have q16 := fun (q14 : Tropic.Good q5 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q5 true true q9) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q9) (@And.left _ _ (@Cloud_growth _)) (Tropic.Step.of_zero q5 q9 true q14)
   let q17 := Tropic.Step.two q5
   have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 3 q9 9 rfl rfl
   have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 horizonH q9) (Cloud 1))
   have q20 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q10 (Tropic.Step.cost_lb q5 q9) q16 q19
   have q22 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 8 (Tropic.Op.sub q5 q2 q9) 9 rfl rfl
   have q23 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q9)) (Tropic.Op.leSub q5 q2 q9) (cloud a)
   have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 0 q6 9 rfl rfl
   have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 1 q2 9 rfl rfl
   have q35 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
   have q37 := @Nat.le_of_ble_eq_true (Nat.succ 1) 685000000 rfl
   have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Cloud 1) q6) (@Iff.refl _) (Cloud_gap q37)
   have q39 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 4 (Cloud 1) 9 rfl rfl
   have q40 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) 5 (Tropic.Step.cost q5
     (Cloud 1)) 9 rfl rfl
   have q41 := Tropic.Mag.weak _ _ _ q17 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q5 (Cloud 1)) (Tropic.Step.cmp_z _ _ _ _ q38) q19
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q11)) _ q41
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q33)) _ q42
   have q44 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
     (fun h => Cloud 1) fun h => Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
   have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q39 q38 q8 _ q43 q44
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Cloud 1) horizonH q6) (Iff.refl (¬Grow (Cloud 1) horizonH 1)) (And.right (And.right (Cloud_growth 1)))
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q33)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q9
     (Tropic.Mag.leftMark _ _ _ _ q11))) _ (@Tropic.Mag.weak q5 _ _ q17 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 _ _ q6 q46) q19))
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) q46 q8 _ q47 (@Tropic.checked q5 _ _ 9 rfl rfl)
   have q50 := fun (q1 : ¬Grow horizonH q2 1) => have q28 := (fun (q26 : Tropic.Good q5 true true q2) => have q27 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard A)) q26 :); (Tropic.Step.cmp_z q5 horizonH q2 q6 q1 q27 :) :);
     have q30 := (fun (q21 : ¬Tropic.Cmp q5 q17 q2 q9) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q18 q21) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 8))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 9 rfl rfl) q9 _ q18 q2 _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q9))) _ q24 :); (Tropic.Lin.finish q5
     ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q9) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Cloud 1) fun h =>
     Tropic.Step.cost q5 (Cloud 1)) (Tropic.fork q5 6 (fun h => horizonH) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 horizonH) fun h => Tropic.Op.sub q5 q2 q9))) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1))
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q25 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q28 :) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q18 (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 horizonH q2 q6 q1) q19 :); have q32 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q20 _ q31) :);
     have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q34 q1 q8 _ q32 q35 :); have q49 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q45) q48 :); (Tropic.Mag.finish _ _ q49 :)
   exact Classical.byContradiction q50)

theorem fits_finset [f : HFinite A] (m : pound.Mod (hcard A)) : Fits (HFinset A) := by
  unfold Fits
  have : hlog (max 1 (hcard (HFinset A) : ℝˢ)) = hcard A * hlog 2 := by
    (suffices q0 : ∀ {A : Type} [f : Finite A], Real.log (max (OfNat.ofNat (nat_lit 1)) (Nat.cast (Nat.card (Finset A)))) = Nat.cast (Nat.card A) * Real.log (Nat.cast (nat_lit 2)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 : (Hy ℝ) := hnatCast (hcard (HFinset A))
        let q8 := max 1 q7
        have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (HFinset A))
        have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q19 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard A)) (hlog 2)
        have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q4 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ A _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q31 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _
          (fun i => 1) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 1) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFinset A) _ (fun i => Finset (q2 (q5.run i)))
          (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ A q2 q3 q5))) :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (HFinset A)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (HFinset A)) _ (fun i => Nat.card (Finset (q2 (q5.run i))))
          (@Transfer.Prog.models_empty q5.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q7 _ (fun i => Nat.cast (Nat.card (Finset (q2 (q5.run i))))) q9 (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax 1 q7) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q8 _ (fun i => max 1 (Nat.cast (Nat.card (Finset (q2
          (q5.run i)))))) (@Transfer.Prog.models_empty q5.stage) q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q8) _ q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
          (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard A) _ (fun i => Nat.card (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run i)))) (@Transfer.Prog.models_empty q5.stage) q23 :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ (Nat.cast 2)) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q25 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hlog 2) _ (fun i => Real.log (Nat.cast 2)) q24 q26 :); have q28 := (Transfer.tr_eq _ _ (hlog q8) _ _ _ q17 (Transfer.Prog.rep_read _ _ _ _ _ q19 _ q27) :);
          have q30 := (Transfer.finish _ _ q28 (fun (q29 : ShelfModel.Sample) => @q0 _ (q6 q29)) :); (Transfer.doneBase q5.stage _ q30 :) :); (Transfer.dischargeProof _ _ _ f _ q4 q31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q32 :)
        exact Transfer.doneClose _ _ q34); clear A fits_finset f m; intro A f)
    let := Fintype.ofFinite A
    simp only [Nat.card_eq_fintype_card, Fintype.card_finset]
    push_cast
    rw [max_eq_right (one_le_pow₀ (by norm_num)),Real.log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := hlog (max 1 (hnatCast (hcard (HFinset A))))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Slack 692000000
   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
   let q9 := Scale.v pound
   let q10 := Tropic.Step.one q5
   have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@SlackS_cmp _)) q8
   let q12 : (Hy ℝ) := hnatCast (hcard A)
   have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q14 := hlog 2
   let q15 := q12 * q14
   let q16 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => q12)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q14) fun h => q15) (Tropic.fork q5 5
     (fun h => Tropic.Op.sub q5 q2 q15) fun h => Tropic.Op.sub q5 q14 q10)) }
   have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl)
   have q18 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q17)
   have q22 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 q2 q15) 13 rfl rfl
   have q23 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q15) this)
   let q32 := Tropic.Step.two q5
   have q38 := Tropic.spot_intro q5 q16 6 (Tropic.Op.sub q5 q14 q10) 13 rfl rfl
   have q39 := @Iff.mp (q14 ≤ 1) (Tropic.Good q5 true true (Tropic.Op.sub q5 q14 q10)) (Tropic.Op.leSub q5 q14 q10) (@And.right _ _ hlog_two)
   have q55 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
     (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))))) 13 rfl rfl
   have q57 := fun (q1 : ¬Scale.Mod pound q2) => have q28 := (fun (q26 : Tropic.Good q5 true true q2) => have q27 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _ (@nn _)) q26 :); (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q27 :) :); have q30 := (fun
     (q20 : ¬Tropic.Promo q5 true q2 q15) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q20 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q21
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q2 _ (@Tropic.Lin.radd q5 q16 _ _
     (@Tropic.spot_intro q5 q16 5 _ 13 rfl rfl) q15 _ (@Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q2 _ (Tropic.spot_intro q5 q16 1 q2 13 rfl rfl) (@Tropic.Op.subRow q5 q2 q15))) _ q24 :); (Tropic.Lin.finish q5 q16 true q2 true
     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q16 1 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q25 0 (@Tropic.checked q5 q16 _ 13 rfl rfl) q28 :) :);
     have q31 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30) :); have q34 := (fun (q19 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ q32 _ _ q31 (Tropic.Step.cmp_z q5 q9 q2 q10 q1)
     (Tropic.Step.prod_left q5 q12 q14 q15 rfl q19) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl) m q34 (Tropic.Mag.rootMark q5 q9) :);
     have q45 := (fun (q42 : Tropic.Good q5 true true q14) => have q43 := (Tropic.Step.prod_sign q5 q12 q14 q15 rfl false true (trop_hnatCast (hcard A)) q42 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q30) q43 :) :);
     have q47 := (fun (q36 : ¬Tropic.Cmp q5 q32 q14 q10) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q16 _ q14 _ (@Tropic.Lin.radd q5 q16 _ _
     (@Tropic.spot_intro q5 q16 6 _ 13 rfl rfl) q10 _ (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 3 q14 13 rfl rfl) (@Tropic.Op.subRow q5 q14 q10))) _ q40 :); (Tropic.Lin.finish q5 q16 true q14 true
     (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q16 3 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q41 0 (@Tropic.checked q5 q16 _ 13 rfl rfl) q45 :) :); have q50 := (fun
     (q48 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ q32 _ _ q31 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Step.prod_right q5 q12 q14 q15 rfl q48) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q16 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl) (Classical.byContradiction q47) q50 (Tropic.Mag.twoMark q5 q9) :); have q52 := (Tropic.Mag.weak _ _ _ q32 _ _
     (Tropic.spot_intro q5 q16 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) q31 (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (Tropic.Mag.twoMark q5 q9) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 q9 _
     (@Tropic.Mag.ofMul q5 q16 q12 _ (Tropic.spot_intro q5 q16 2 q12 13 rfl rfl) q14 _ (@Tropic.spot_intro q5 q16 3 q14 13 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 4 q15 13 rfl rfl) rfl (@Tropic.Step.cmp_link q5 q32 q2 q15 q31
     (Tropic.Step.cmp_z q5 q9 q2 q10 q1)))) _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) :); have q54 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q18 _ q35) _ q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q16 0 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 13 rfl rfl) q1 q11 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

theorem card_fin_cast (n : ℕˢ) :
    (hcard (HFin n) : ℝˢ) = n := by rw [hcard_hFin]
theorem card_prod_cast (A B : NSA.Obj.{0}) :
    (hcard (A ×ᵢ B) : ℝˢ) = hcard A * (hcard B : ℝˢ) := by (suffices q0 : ∀ (A B : Type), Nat.cast (Nat.card (A × B)) = HMul.hMul (α := ℝ) (Nat.cast (Nat.card A)) (Nat.cast (Nat.card B)) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               have q6 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (ProdObj A B))
                                                               have q13 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hcard A)) (hnatCast (hcard B))
                                                               have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q7 :);
                                                                 have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q2 i)) (@Transfer.Prog.models_empty q1) q14 :);
                                                                 have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                 (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 i))) (@Transfer.Prog.models_empty q1) q16 :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 B q4) =>
                                                                 have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 q7 q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q8 :);
                                                                 have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj A B) _ (fun i => q2 i × q4 i) (@Transfer.Prog.models_empty q1) q9 :);
                                                                 have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ProdObj A B)) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard
                                                                 (ProdObj A B)) _ (fun i => Nat.card (q2 i × q4 i)) (@Transfer.Prog.models_empty q1) q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ B _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 B) _ q18 :);
                                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard B) _ (fun i => Nat.card (q4 i)) (@Transfer.Prog.models_empty q1) q19 :);
                                                                 have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard B)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                 (hnatCast (hcard B)) _ (fun i => Nat.cast (Nat.card (q4 i))) q17 q21 :); have q23 := (Transfer.tr_eq _ _ (hnatCast (hcard (ProdObj A B))) _ _ _
                                                                 (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q22) :); have q25 := (fun (q24 : ShelfModel.Sample) => q0 (q2 q24) (q4 q24) :);
                                                                 (Transfer.doneBase q1 _ (Transfer.finish _ _ q23 q25) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                                               exact Transfer.doneClose _ _ q31); clear A B; intro A B); simp
theorem card_bit_cast : (hcard Bit : ℝˢ) = 2 := by
  (suffices q0 : Eq (α := ℝ) (Nat.cast (Nat.card Bool)) (Nat.cast (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Bit)
      have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
      have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Bool
      have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q2 q3
      have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Bit) _ q4
      have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Bit) _ (fun i => Nat.card Bool) q2 q5
      have q7 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Nat.cast 2)
      have q8 := Transfer.tr_eq _ _ (hnatCast (hcard Bit)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) q7
      exact Transfer.finish _ _ q8 (fun (q9 : ShelfModel.Sample) => q0))); simp [Nat.card_eq_fintype_card]

theorem fits_bit : Fits Bit := .of (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (Hy ℝ) := hnatCast (hcard Bit)
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        let q6 := Slack 692000000
                                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                                          (Tropic.Step.of_zero q5 q6 true q3)
                                        let q9 := Tropic.Step.one q5
                                        have q10 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                        have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 2 2 11 rfl rfl
                                        have q14 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 0 q9 11 rfl rfl
                                        have q15 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (Tropic.Op.castRow q5 2)
                                        have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 2)
                                        have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                        have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 3
                                          (Tropic.Op.sub q5 q2 2) 11 rfl rfl
                                        have q19 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) card_bit_cast)
                                        have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) 1 q2 11 rfl rfl
                                        have q31 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 11 1))))) 11 rfl rfl
                                        have q33 := fun (q1 : ¬Scale.Mod pound q2) => have q26 := (fun (q23 : Tropic.Good q5 true true q2) => have q24 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard Bit)) q23 :); (Tropic.Step.cmp_z q5
                                          (Scale.v pound) q2 q9 q1 q24 :) :); have q28 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q9) => have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q11) 2 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 q19) :);
                                          have q22 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q17) _ q21 :); (Tropic.Lin.finish q5
                                          ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => 2) fun h => Tropic.Op.sub q5 q2 2) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1))
                                          (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 2)) 1) (Tropic.Pack.swap
                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q22 0
                                          (@Tropic.checked q5 _ _ 11 rfl rfl) q26 :) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q14 (Classical.byContradiction q28) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q9 q1)
                                          (Tropic.Mag.twoMark q5 (Scale.v pound)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q29 q1 q10 _ q30 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                        exact Classical.byContradiction q33))
theorem fits_reads : Fits Reads := fits_finset (by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast (hcard Pairing)
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Slack 692000000
                                                    let q7 := Tropic.Step.zero q5
                                                    have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _))
                                                      (Tropic.Step.of_zero q5 q6 true q3)
                                                    let q10 := Tropic.Step.one q5
                                                    have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                                                    let q13 := Tropic.Step.two q5
                                                    let q14 : (Hy ℝ) := hnatCast (hcard Bit)
                                                    let q15 : (Hy ℝ) := hnatCast (hcard Bank)
                                                    let q16 := Q 506000000
                                                    have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q18 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q2) (Tropic.fork q5 2 (fun h => q14)
                                                                                       fun h => q15)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q14 * q15) fun h => Tropic.Step.cost q5 q16) (Tropic.fork q5 6 (fun h => q16) fun h =>
                                                                                       Q 509999999))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q6) (Tropic.fork q5 10
                                                      (fun h => Tropic.Op.sub q5 q2 (q14 * q15)) fun h => 2)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => Tropic.Op.sub q5 q14 2) fun h => Tropic.Op.sub q5 q15 (hnatCast N))
                                                      (Tropic.fork q5 14 (fun h => hnatCast N) fun h => Tropic.Op.sub q5 (hnatCast N) q16))) }
                                                    have q19 := Tropic.spot_intro q5 q18 10 (Tropic.Op.sub q5 q2 (q14 * q15)) 15 rfl rfl
                                                    have q20 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_prod_cast _ _))
                                                    have q31 := Tropic.spot_intro q5 q18 4 (q14 * q15) 15 rfl rfl
                                                    have q34 := Tropic.spot_intro q5 q18 5 (Tropic.Step.cost q5 q16) 15 rfl rfl
                                                    have q35 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q16) (Q 509999999))
                                                    have q36 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q35)
                                                    have q39 := fun (q37 : Tropic.Good q5 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q5 true true q16) (Tropic.Op.ltNot q5 q7 q16) (@And.left _ _ (@Q_large _))
                                                      (Tropic.Step.of_zero q5 q16 true q37)
                                                    have q40 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q16) (Q 509999999))
                                                    have q41 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q5 q18 6 q16 15 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q5 q16) q39 q40
                                                    have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q36) _ q41
                                                    have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 11 _ 15 rfl rfl) q10 _
                                                      (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 12 _ 15 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 q18 11 _ 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) (@Tropic.Op.subRow q5 q14 _))
                                                    have q47 := Tropic.spot_intro q5 q18 12 (Tropic.Op.sub q5 q14 2) 15 rfl rfl
                                                    have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 _) card_bit_cast)
                                                    have q61 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 13 _ 15 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 q18 14 _ 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 3 q15 15 rfl rfl) (@Tropic.Op.subRow q5 q15 _)) _ (@Tropic.Lin.radd q5 q18 _ _
                                                      (@Tropic.spot_intro q5 q18 15 _ 15 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 6 q16 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 14 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q16)))
                                                    have q62 := Tropic.spot_intro q5 q18 13 (Tropic.Op.sub q5 q15 (hnatCast N)) 15 rfl rfl
                                                    have q63 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 _) (@card_fin_cast _))
                                                    have q64 := Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q62 q63)
                                                    have q66 := Tropic.spot_intro q5 q18 15 (Tropic.Op.sub q5 (hnatCast N) q16) 15 rfl rfl
                                                    have q67 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q16) (@QN_cast _))
                                                    have q80 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 3)))))))) 15 rfl rfl
                                                    have q82 := Tropic.spot_intro q5 q18 7 (Q 509999999) 15 rfl rfl
                                                    have q83 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509999999 rfl
                                                    have q84 := @Iff.mp _ (¬Tropic.Cmp q5 q16 (Q 509999999) q10) (@Iff.refl _) (Q_gap q83)
                                                    have q85 := Tropic.Mag.weak _ _ _ q13 _ _ q82 _ _ (@Tropic.spot_intro q5 q18 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q84) q40
                                                    have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ _ _ (@Tropic.spot_intro q5 q18 8 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q35)) _ q85
                                                    have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl))) _ q86
                                                    have q88 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 7))))))) 15 rfl rfl
                                                    have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) _ _ q82 q84 q11 _ q87 q88
                                                    have q90 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                    have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 9 q6 15 rfl rfl) q90 q11 _ (@Tropic.Mag.weak q5 q18 _ _ q6 _
                                                      (Tropic.spot_intro q5 q18 9 q6 15 rfl rfl) q10 _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ q16
                                                      (Tropic.Mag.leftMark _ _ _ _ q35))) (@Tropic.checked q5 q18 _ 15 rfl rfl)
                                                    have q93 := fun (q1 : ¬Scale.Mod pound q2) => have q27 := (fun (q24 : Tropic.Good q5 true true q2) => have q25 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard
                                                      (ProdObj Bit Bank))) q24 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1 q25 :) :); have q29 := (fun (q12 : ¬Tropic.Cmp q5 q13 q2 (q14 * q15)) =>
                                                      have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q18 4 _ 15 rfl rfl) q12 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                      (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) q2 _
                                                      (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q22 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 15 1))
                                                      (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) q23 0
                                                      (@Tropic.checked q5 q18 _ 15 rfl rfl) q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) :);
                                                      have q32 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q15 15 rfl rfl) _ _ q31 (@Eq.refl (NSA.Obj.El (fixed ℝ))
                                                      (q14 * q15)) q30 :); have q33 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q16) (Q 509999999)) _ q32 :); have q53 := (fun
                                                      (q51 : Tropic.Good q5 true true q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (@Tropic.Step.prod_left q5 q14 q15 _
                                                      (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * q15)) (@Tropic.Step.sign_zero q5 q14 (@trop_hnatCast _) q51)) :); have q55 := (fun (q43 : ¬Tropic.Cmp q5 q13 q14 q10) =>
                                                      have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) q43 :); have q46 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 0))) q45 2 :); have q49 := (Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q47 q48) :);
                                                      have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q44) _ q49 :); (Tropic.Lin.finish q5 q18 true q14 true (Tropic.Pack.spot (Nat.pow 15 2))
                                                      (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 11)) 1)
                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 12))))) q50 0 (@Tropic.checked q5 q18 _ 15 rfl rfl) q53 :) :); have q58 := (fun (q56 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (@Tropic.Step.prod_left q5 q14 q15 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * q15)) q56) :);
                                                      have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) (Classical.byContradiction q55) q58 q40 :);
                                                      have q71 := (fun (q69 : Tropic.Good q5 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1)
                                                      (@Tropic.Step.prod_right q5 q14 q15 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * q15)) (@Tropic.Step.sign_zero q5 q15 (@trop_hnatCast _) q69)) :); have q73 := (fun
                                                      (q60 : ¬Tropic.Cmp q5 q13 q15 q16) => have q65 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 6 q16 15 rfl rfl) q60 :); have q68 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q66 q67) :);
                                                      (Tropic.Lin.finish q5 q18 true q15 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q18 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 15 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 0
                                                      (@Tropic.checked q5 q18 _ 15 rfl rfl) q71 :) :); have q76 := (fun (q74 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
                                                      (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (@Tropic.Step.prod_right q5 q14 q15 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q14 * q15)) q74) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _
                                                      (Tropic.spot_intro q5 q18 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q16 15 rfl rfl) (Classical.byContradiction q73) q76 q40 :); have q78 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.weak q5 q18 _ q13 q2 _ (@Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) _ _ q31 (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q40) _
                                                      (Tropic.Mag.plus _ _ _ _ q59 _ q77) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q33 _ q42) _ q78 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (Tropic.spot_intro q5 q18 0 q10 15 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 15 rfl rfl) q1 q11 _ q79 q80 :); have q92 := (Tropic.Mag.joinOut _ _ _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q81 q89) q91 :); (Tropic.Mag.finish _ _ q92 :)
                                                    exact Classical.byContradiction q93))
scoped instance : HFinite Reads := by (suffices q0 : ∀ (capture : ℕ), Finite (Finset (Bool × Fin capture)) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q17 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                            (@Transfer.tr_std q1 Type Bool) :); have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                            (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :);
                                            have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Reads _ (fun i => Finset (Bool × Fin (q2 i))) (@Transfer.Prog.models_empty q1) q10 :);
                                            have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q11 :); have q14 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite Reads) _ q12) (fun (q13 : ShelfModel.Sample) => q0
                                            (q2 q13)) :); (Transfer.doneBase q1 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                          exact Transfer.doneClose _ _ q17); intro capture); infer_instance
scoped instance : Testable Reads := fits_reads.test

end OAI.NumberTheory.RankCircuits.XTR.Player
