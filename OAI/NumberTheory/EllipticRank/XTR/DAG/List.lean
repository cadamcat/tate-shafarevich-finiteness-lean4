-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Bill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

/-- A flag-like list of sectors. Not required tight (see `clean`). -/
structure Ready (n : ℤˢ) (x : ℤˢ → V.Sector) : Prop where
  leg : Legal x
  anti : Antitone x
  below {i} : i ≤ 0 → x i = v.north
  above {i} : n < i → x i = v.south

def clean (x : ℤˢ → V.Sector) := ∀ i, v.Tight (x i)

def nil (i : ℤˢ) := if i ≤ 0 then v.north else v.south
theorem legal_nil : Legal v.nil := by unfold nil; exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ =>
                                        ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto 0 J))) (legal_auto v.north J) (legal_auto v.south J)

theorem ready_nil : v.Ready 0 v.nil where
  leg := by exact fun I => legal_nil v I
  anti i j h := by
    unfold nil; split
    · next e => rw [if_pos (h.trans e)]
    · split; exact v.ord; exact le_rfl
  below e := if_pos e
  above e := if_neg (not_le.mpr e)

theorem clean_nil : v.clean v.nil := by
  intro i; unfold nil; split; exact v.tight_north; exact v.tight_south

variable {v} {N m n : ℤˢ} {x y : ℤˢ → V.Sector}

namespace Ready
variable (h : v.Ready n x)
include h

theorem mono (le : n ≤ m) : v.Ready m x :=
  ⟨h.leg,h.anti,h.below,fun k => h.above (le.trans_lt k)⟩

theorem lower (i) : v.south ≤ x i :=
  (h.above (lt_of_lt_of_le (show n < n+1 by linarith) (le_max_left _ i))).symm.trans_le
    (h.anti (le_max_right ..))

theorem upper (i) : x i ≤ v.north :=
  (h.anti (min_le_right 0 i)).trans_eq (h.below (min_le_left ..))

theorem clean_of (cap : FitsZ G N) (size : n ≤ N)
    (l : v.bill cap x n ≤ₐ[H.res G.v] 0) : v.clean x := by
  intro i
  rcases le_or_gt i 0 with lo|lo
  · rw [h.below lo]; exact v.tight_north
  rcases lt_or_ge n i with hi|hi
  · rw [h.above hi]; exact v.tight_south
  obtain ⟨j,j0,rfl⟩ : ∃ j, 0 ≤ j ∧ i = j+1 := by
    (suffices q0 : ∀ (x21 : ℤ), (@LT.lt ℤ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) x21) → @Exists ℤ (fun (j : ℤ) => @And (@LE.le ℤ _ (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) j)
       (@Eq ℤ x21 (@HAdd.hAdd ℤ ℤ ℤ _ j (@OfNat.ofNat ℤ (nat_lit 1) One.toOfNat1)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q27 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℤ 0) :); have q25 := (fun
          (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 i q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q5 :); have q24 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q20 := (fun (q9 : NSA.Obj.El (fixed ℤ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℤ) (q12 : Rep q10.stage q9 q11) =>
          have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std q10.stage ℤ 0) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
          (fixed ℤ) _ q9 _ q11 q13 q12 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q9 _ q11
          (@Transfer.Prog.models_empty q10.stage) q12 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q10.stage ℤ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℤ Int.instAdd q9 1) _ q17 :); have q19 := (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q18 :); (Transfer.tr_and _ _ _ _ q15 q19 :) :); have q21 := (Transfer.tr_ex _ _ (fun j =>
          0 ≤ j ∧ i = j + 1) (fun i j => 0 ≤ j ∧ q2 (q7.run i) = j + 1) (@Transfer.tr_std q7.stage Type ℤ) q20 :); have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => q0 _ (q8 q22)) :);
          (Transfer.doneBase q7.stage _ q23 :) :); (Transfer.dischargeProof _ _ _ lo _ q6 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q25 :)
        exact Transfer.doneClose _ _ q27); clear i lo hi; intro i lo); exact ⟨i-1,by omega⟩
  have lt : j < N := by linarith
  have e := v.bill_mono cap h.leg hi
  rw [v.bill_step cap h.leg j0 lt] at e
  exact v.tight_iff.mpr ⟨h.lower _,h.upper _, by
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @Scale.instIsStrictOrderedRingR H
     let q4 : Tropic.Kit := { K := Scale.R H, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
     let q5 := toll v (x (j + 1)) - 0
     let q6 := max q5 0
     let q7 := Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)
     let q8 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => max (bill v cap x n - 0) 0) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4
                                       (Tropic.fork q4 3 (fun h => q7) fun h => q5) (Tropic.fork q4 5 (fun h => Tropic.Step.zero q4) fun h => toll v (x (j + 1))))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q6 q5)
       (Tropic.fork q4 8 (fun h => bill v cap x j) fun h => bill v cap x j + toll v (x (j + 1)))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (bill v cap x j + toll v (x (j + 1))) (bill v cap x n)) fun h =>
       bill v cap x n) (Tropic.fork q4 12 (fun h => bill v cap x n - 0) fun h => Tropic.Op.sub q4 (max (bill v cap x n - 0) 0) (bill v cap x n - 0)))) }
     have q9 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 q6 q5) 29 rfl rfl
     have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q4 q8 4 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 q6 29 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
     have q11 := Tropic.spot_intro q4 q8 5 (Tropic.Step.zero q4) 29 rfl rfl
     have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q7 29 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro q4 q8 2 q6 29 rfl rfl) (Tropic.Op.subRow q4 q6 (Tropic.Step.zero q4))
     have q13 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q12)
     have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ q5 _ (@Tropic.spot_intro q4 _ 4 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 29 rfl rfl)
       (@Tropic.Op.subRow q4 _ _))) _ q13
     have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 6 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 9 _ 29 rfl rfl) rfl)) _
       (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 9 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _))
     have q16 := Tropic.spot_intro q4 q8 12 (bill v cap x n - 0) 29 rfl rfl
     have q17 := Tropic.spot_intro q4 q8 11 (bill v cap x n) 29 rfl rfl
     have q18 := Tropic.Op.subRow q4 (bill v cap x n) (Tropic.Step.zero q4)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q11 _ _ q17 q18) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 13 _ 29 rfl rfl) _ _ q16 _ _
       (@Tropic.spot_intro q4 q8 0 _ 29 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q20 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q19)
     have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R H) (Tropic.Step.zero q4))
     let q24 := Tropic.Step.two q4
     have q29 := Tropic.Lin.ofGood _ _ false q6 false _ _ q11 rfl
     have q32 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
     have q41 := Tropic.spot_intro q4 q8 8 (bill v cap x j) 29 rfl rfl
     have q42 := @bill_nonneg _ _ D κ C _ _ _ O v _ cap _ (leg h) j
     have q43 := Tropic.spot_intro q4 q8 10 (Tropic.Op.sub q4 (bill v cap x j + toll v (x (j + 1))) (bill v cap x n)) 29 rfl rfl
     have q44 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (bill v cap x j + toll v (x (j + 1))) (bill v cap x n))) (@Tropic.Op.leSub q4 _ _) e
     have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ true q7 false _ _ q41 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44)
     have q47 := Tropic.Op.maxX q4 (bill v cap x n - 0) (Tropic.Step.zero q4)
     have q48 := Tropic.Lin.ofGood _ _ true q7 false _ _ (@Tropic.spot_intro q4 q8 13 _ 29 rfl rfl) q47
     have q59 := Tropic.spot_intro q4 q8 1 (Tropic.Step.one q4) 29 rfl rfl
     have q62 := Tropic.spot_intro q4 q8 0 (max (bill v cap x n - 0) 0) 29 rfl rfl
     have q63 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.res H (Scale.v G)) (Tropic.Step.one q4) (max (bill v cap x n - 0) 0)) (@Iff.refl _) l
     have q64 := Tropic.checked q4 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
     have q66 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (toll v (x (j + 1))) 0) => have q26 := (fun (q25 : ¬Tropic.Cmp q4 (Scale.res H (Scale.v G)) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
       have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) l)) :); have q34 := (fun (q23 : ¬Tropic.Cmp q4 q24 q6 q7) =>
       have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q8 3 q7 29 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q29 (Tropic.Pack.spot (Nat.pow 29 3)) q28 :);
       have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q8 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q30 :); (Tropic.Lin.finish q4 q8 false q6 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q8 2 q6 29 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 3)))) q31 0 q32 q27 :) :); have q37 := (fun (q22 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 q6 q5)) => have q35 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q22 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q35 :) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5))
       (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q38) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q20) _ q39 :);
       have q54 := (fun (q51 : Tropic.Good q4 true true q7) => have q52 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q4 q5 (Tropic.Step.zero q4)) q51 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q52 :) :);
       have q56 := (fun (q2 : ¬Tropic.Promo q4 true q7 (max (bill v cap x n - 0) 0)) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q4 q8 0 _ 29 rfl rfl) q2 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 0))) q46 (Tropic.Pack.spot (Nat.pow 29 13)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q40 _ (Tropic.Lin.plus _ _ _ _ _ q45 _ q49) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot
       (Nat.pow 29 3)) (@Tropic.spot_intro q4 _ 3 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
       (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot
       (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 13))))) q50 0 (@Tropic.checked q4 q8 _ 29 rfl rfl) q54 :) :);
       have q57 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q59 _ _
       (Tropic.spot_intro q4 q8 2 q6 29 rfl rfl) (Classical.byContradiction q26) (@Tropic.Step.cmp_z q4 _ _ _ (@Iff.mp _ _ (@Iff.refl _) l)) (Tropic.Mag.rootMark q4 (Scale.res H (Scale.v G))) :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _
       (@Tropic.Mag.plus q4 q8 _ _ (@Tropic.Mag.weak q4 q8 _ q24 q6 _ (Tropic.spot_intro q4 q8 2 q6 29 rfl rfl) q7 _ (Tropic.spot_intro q4 q8 3 q7 29 rfl rfl) (Classical.byContradiction q34) q27 (@Tropic.Mag.twoMark q4 _)) _
       (@Tropic.Mag.weak q4 q8 _ q24 q7 _ (Tropic.spot_intro q4 q8 3 q7 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 0 _ 29 rfl rfl) q57 q58 (@Tropic.Mag.twoMark q4 _))) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q59 q63
       (Tropic.Step.cmp_link _ q24 _ _ q57 q58) _ q61 q64 :); (Tropic.Mag.finish _ _ q65 :)
     exact Classical.byContradiction q66)⟩

end Ready

theorem clean.bill (cx : v.clean x) (cap : FitsZ G N) (lx : Legal x) (n) :
    v.bill cap x n ≤ₐ[H.res G.v] 0 := by
  have := (cap.mono v.fine).seg
  have := cap.seg
  have e := Scale.sum_nonpos_thru v.fine
    (fun j : ZSeg 0 N =>
      if 0 < ZSeg.val j ∧ ZSeg.val j ≤ n then v.toll (x
        (ZSeg.val j)) else 0) (by exact fun I => plot_fun fun J r x_1 a => plot_ite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) ‹Plot x_1›))))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) ‹Plot x_1›))) (legal_auto n J)))) (Plot.app (legal_toll v J) (Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) ‹Plot x_1›)))) (legal_auto 0 J)) (by
        intro j; split
        · (set_option backward.isDefEq.respectTransparency false in
           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
           let q5 := Scale.R.val (Scale.res H (Scale.v G))
           let q8 := Tropic.Step.one q4
           let q9 := max (Scale.R.val (toll v (x (ZSeg.val j))) - 0) 0
           have q11 := fun (q7 : Tropic.Cmp q4 q5 q8 q9) => Iff.mp (@Iff.refl _) (toll_tight _ (cx (ZSeg.val j))) (@Iff.mpr _ _ (@RTrop.grow H _ _ _) q7)
           let q16 := Tropic.Step.two q4
           let q17 := Tropic.Step.cost q4 (Scale.v G)
           have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
           let q19 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.v G - q5) fun h => q8) (Tropic.fork q4 2 (fun h => q17) fun h => Scale.v G)) (Tropic.fork q4 5
             (Tropic.fork q4 4 (fun h => q5) fun h => 2) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 2 (Scale.v G)) (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q5) fun h => q9))) }
           have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl)
           have q21 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q20)
           have q24 := fun (q22 : Tropic.Good q4 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q22)
           have q30 := Tropic.spot_intro q4 q19 3 (Scale.v G) 11 rfl rfl
           have q32 := Tropic.spot_intro q4 q19 7 (Tropic.Step.cost q4 q5) 11 rfl rfl
           have q33 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rootMark q4 q5)
           have q35 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.rscale q4 q19 _ _ (@Tropic.spot_intro q4 q19 5 _ 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
             (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 6 _ 11 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q4 q19 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
           have q36 := Tropic.spot_intro q4 q19 6 (Tropic.Op.sub q4 2 (Scale.v G)) 11 rfl rfl
           have q37 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
           have q40 := fun (q34 : ¬Tropic.Promo q4 true q8 (Scale.v G)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q34) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q36 q37) :); (Tropic.Lin.finish q4 q19 true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                  (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                                                                                                  (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 1 (@Tropic.checked q4 q19 _ 11 rfl rfl)
                                                                                                  (Tropic.Step.pos_one q4) :)
           have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
           have q42 := Tropic.Step.cmp_link _ q16 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q11)
           have q52 := Tropic.spot_intro q4 q19 0 (Scale.v G - q5) 11 rfl rfl
           have q55 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q40)
           have q59 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q20)
           have q60 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q19 2 q17 11 rfl rfl)
           have q62 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q8 (Scale.v G - q5)) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))
           have q63 := Tropic.checked q4 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 11 1))) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
           have q65 := fun (q1 : ¬AlmostLE (Scale.v G) (Scale.R.val (toll v (x (ZSeg.val j)))) 0) => have q13 := (fun (q12 : ¬Tropic.Cmp q4 (Scale.v G) q8 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :);
             have q14 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q11) :); have q29 := (fun (q15 : Tropic.Cmp q4 q16 q17 q8) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _
             (Tropic.spot_intro q4 q19 2 q17 11 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) q15 q24 (Tropic.Mag.twoMark q4 q5) :); have q26 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 q17 11 rfl rfl) _
             (Tropic.Mag.plus _ _ _ _ q21 _ q25) (@Tropic.checked q4 q19 _ 11 rfl rfl) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 q9 11 rfl rfl)
             (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q11) q26 :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 q8 11 rfl rfl) q11 q14 _ q27
             (@Tropic.checked q4 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :); have q31 := (Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q4 q19 2 q17 11 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q29) q24
             (Tropic.Mag.twoMark q4 q5) :); have q50 := (fun (q6 : Tropic.Promo q4 true (Scale.v G) q5) => have q43 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q6) q42 :); have q44 := (Tropic.Mag.weak _ _ _ q16 _ _
             (Tropic.spot_intro q4 q19 4 q5 11 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q5) q43 (Tropic.Mag.twoMark q4 q5) :); have q45 := (Tropic.Mag.weak _ _ _ q16 _ _ q30 _ _ (Tropic.spot_intro q4 q19 4 q5 11 rfl rfl)
             (Tropic.Step.promo_cmp _ _ _ _ q6) q42 (Tropic.Mag.twoMark q4 q5) :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q33) _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) :);
             have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) _ q46 (@Tropic.checked q4 q19 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) _ _
             (Tropic.spot_intro q4 q19 8 q9 11 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q11) q47 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 11 rfl rfl) _ _
             (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) q11 q14 _ q48 (@Tropic.checked q4 q19 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
             (Tropic.spot_intro q4 q19 4 q5 11 rfl rfl) q50 :); have q57 := (fun (q2 : ¬Tropic.Promo q4 true (Scale.v G) (Scale.v G - q5)) => have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q51
             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q2) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _
             (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 4 q5 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q5))) _ q53 :); (Tropic.Lin.finish q4 q19 true (Scale.v G) true
             (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
             (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q54 0 (@Tropic.checked q4 q19 _ 11 rfl rfl) q55 :) :);
             have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) _ (@Tropic.Mag.plus q4 q19 _ _ (@Tropic.Mag.weak q4 q19 _ q16 q17 _
             (Tropic.spot_intro q4 q19 2 q17 11 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q29) q24 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q19 _ q16 _ _ q30 _ _ q52 q58 q42 (@Tropic.Mag.twoMark q4 _))) :);
             have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q4 q19 1 q8 11 rfl rfl) q62 (Tropic.Step.cmp_link _ q16 _ _ q58 q42) _ q61 q63 :); (Tropic.Mag.finish _ _ q64 :)
           exact Classical.byContradiction q65)
        · (set_option backward.isDefEq.respectTransparency false in
           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
           let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
           let q4 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) 0
           let q5 := Tropic.Step.zero q3
           let q6 := max q4 0
           let q7 := Tropic.Op.sub q3 q6 q5
           let q8 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => q5) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 q6 q4) (Tropic.fork q3 3 (fun h => q6) fun h => q7)) }
           have q9 := Tropic.spot_intro q3 q8 2 (Tropic.Op.sub q3 q6 q4) 13 rfl rfl
           have q10 := Tropic.Lin.radd _ _ _ _ q9 _ _ (Tropic.spot_intro q3 q8 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q4)
           have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 4 q7 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 3 q6 13 rfl rfl) (Tropic.Op.subRow q3 q6 q5)
           have q12 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzNeg _ _ _ q11)
           have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q8 0 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q8 1 q5 13 rfl rfl) (Tropic.Op.subRow q3 q5 q5)
           have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
           have q15 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q5)
           have q16 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q3 q8 1 q5 13 rfl rfl) q15
           let q20 := Tropic.Step.one q3
           have q24 := fun (q22 : Tropic.Good q3 false false q20) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q22)
           have q26 := Tropic.Lin.ofGood _ _ false q6 false _ _ (Tropic.spot_intro q3 q8 1 q5 13 rfl rfl) rfl
           have q30 := Tropic.checked q3 q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1))) 13 rfl rfl
           have q43 := fun (q1 : @Not (@AlmostLE (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) (@Scale.R.val H 0) 0)) => have q21 := (fun (q19 : ¬Tropic.Cmp q3 (Scale.v G) q20 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :);
             have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q32 := (fun (q18 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q6 q7) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
             (Tropic.spot_intro q3 q8 4 q7 13 rfl rfl) q18 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q26 (Tropic.Pack.spot (Nat.pow 13 4)) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _
             (@Tropic.Lin.ofZero q3 q8 _ q6 _ (Tropic.Lin.rzNeg _ _ _ q11)) _ q28 :); (Tropic.Lin.finish q3 q8 false q6 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q3 q8 3 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
             (Tropic.Pack.spot (Nat.pow 13 4)))) q29 0 q30 q25 :) :); have q34 := (fun (q17 : ¬Tropic.Good q3 false false (Tropic.Op.sub q3 q6 q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25
             (Tropic.Op.maxComp q3 q4 q5 q17) :); have q35 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) q16 (Tropic.Pack.swap (Tropic.Pack.spot
             (Nat.pow 13 2))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q35) :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q14) _ q36 :); have q41 := (fun (q38 : Tropic.Good q3 true true q7) =>
             have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxY q3 q4 q5) q38 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q25 q39 :) :);
             (Tropic.Lin.finish q3 q8 true q7 true (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot
                (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) q37 0 (@Tropic.checked q3 q8 _ 13 rfl rfl) q41 :)
           exact Classical.byContradiction q43))
  change (v.bill cap x n).val ≤ₐ[G.v] _ at e
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.R.val (Scale.res H (Scale.v G))
   let q7 := Tropic.Step.one q4
   let q8 := Tropic.Step.cost q4 q6
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := @Tropic.Basis.mk q4 (nat_lit 11) (@Tropic.fork q4 (nat_lit 3) (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Scale.v G - q6) fun h => q7) (Tropic.fork q4 2 (fun h => q8) fun h => q6)) (@Tropic.fork q4 (nat_lit 5)
     (Tropic.fork q4 4 (fun h => Scale.v G) fun h => Tropic.Step.cost q4 (Scale.v G)) (@Tropic.fork q4 (nat_lit 6) (fun (h : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Vertical.bill v cap x n - 0)) (@Scale.R.val H 0))
     (Tropic.fork q4 7 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v G)))))
   have q11 := Tropic.spot_intro q4 q10 0 (Scale.v G - q6) 11 rfl rfl
   have q12 := Tropic.spot_intro q4 q10 4 (Scale.v G) 11 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl) _ _ q12 (Tropic.Op.subRow q4 (Scale.v G) q6)
   have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl)
   have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
   have q25 := fun (q23 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
   have q32 := Tropic.spot_intro q4 q10 5 (Tropic.Step.cost q4 (Scale.v G)) 11 rfl rfl
   have q33 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rootMark q4 (Scale.v G))
   have q35 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q10 _ (@Tropic.Lin.rscale q4 q10 _ _ (@Tropic.spot_intro q4 q10 7 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q10 _ _ (@Tropic.spot_intro q4 q10 8 _ 11 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q4 q10 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q36 := Tropic.spot_intro q4 q10 8 (Tropic.Op.sub q4 2 (Scale.v G)) 11 rfl rfl
   have q37 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v G))) (Tropic.Op.leSub q4 2 (Scale.v G)) (Scale.two_le G)
   have q40 := fun (q34 : ¬Tropic.Promo q4 true q7 (Scale.v G)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q12 q34) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q36 q37) :); (Tropic.Lin.finish q4 q10 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 1 (@Tropic.checked q4 q10 _ 11 rfl rfl)
                                                                        (Tropic.Step.pos_one q4) :)
   have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
   have q42 := Tropic.Step.cmp_link _ q5 _ _ q41 (@Tropic.Step.cmp_z q4 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) e))
   have q43 := Tropic.Mag.weak _ _ _ q5 _ _ q12 _ _ q32 (Tropic.Step.cost_lb q4 (Scale.v G)) q42 (Tropic.Mag.twoMark q4 (Scale.v G))
   have q55 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q21)
   have q56 := Tropic.Mag.scaleLB _ _ (Scale.v H) _ _ (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl)
   have q59 := fun (q1 : ¬AlmostLE (Scale.res H (Scale.v G)) (Vertical.bill v cap x n) 0) => have q17 := (fun (q16 : ¬Grow (Scale.res H (Scale.v G)) 1 (max (Vertical.bill v cap x n - 0) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :);
     have q18 := (@Iff.mp _ (@Tropic.Cmp q4 q6 q7 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Vertical.bill v cap x n - 0)) (@Scale.R.val H 0))) (@RTrop.grow H _ _ _) (Classical.byContradiction q17) :);
     have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (@Tropic.Step.cmp_z q4 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) e)) :); have q30 := (fun (q20 : Tropic.Cmp q4 q5 q8 q7) => have q26 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) q20 q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q27 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q22 _ q26) (@Tropic.checked q4 q10 _ 11 rfl rfl) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 11 rfl rfl) q18
     (@Tropic.Step.cmp_z q4 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) e)) q27 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 q10 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) e) q19 _ q28 (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl)
     (Tropic.Step.cost_ub _ _ q30) q25 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Step.cmp_link _ q5 _ _ (Tropic.Step.cost_ub _ _ q30) q25 :); have q50 := (fun (q15 : Tropic.Cmp q4 q5 q6 (Scale.v G)) =>
     have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl) _ _ q12 q15 q44 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q33) _
     (Tropic.Mag.plus _ _ _ _ q43 _ q45) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl) _ q46 (@Tropic.checked q4 q10 _ 11 rfl rfl) :); have q48 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q10 6 _ 11 rfl rfl) q18 (@Tropic.Step.cmp_z q4 _ q7 _ (@Iff.mp _ _ (@Iff.refl _) e)) q47 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 q10 6 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q10 1 q7 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q19 _ q48 (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q53 := (fun
     (q2 : ¬Tropic.Cmp q4 q5 q6 (Scale.v G - q6)) => have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q50) (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q2) :); (Tropic.Lin.finish q4 q10 false q6 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q4 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q51) 0 (@Tropic.checked q4 q10 _ 11 rfl rfl) q44 :) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q53) q44 :); have q57 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q55 _ q56) _ (@Tropic.Mag.plus q4 q10 _ _ (@Tropic.Mag.weak q4 q10 _ q5 q8 _ (Tropic.spot_intro q4 q10 2 q8 11 rfl rfl) q6 _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl) (Tropic.Step.cost_ub _ _ q30) q25
     (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q10 _ q5 q6 _ (Tropic.spot_intro q4 q10 3 q6 11 rfl rfl) _ _ q11 (Classical.byContradiction q53) q44 (@Tropic.Mag.twoMark q4 _))) :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx H _) (@fine G H κ C κ₂ E D V O v))) q54 _ q57
     (@Tropic.checked q4 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
   exact Classical.byContradiction q59)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
