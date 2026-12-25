-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Tuple
public import OAI.NumberTheory.EllipticRank.Rebase.Segment

/-!
# Diminishing charge increments

Apply the spell grading to assemble two column families over one
common family. The charge increment is subadditive because the common family
surjects. We use standard finite iteration; the iteration count does not
have to be bounded independently of the field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open SaleRow

namespace Plates

variable (z : Plates true)
variable {X Y Z A : z.C.Obj}

/-- Charge for a cut with a column family. -/
def charge (f : X ⟶ₕ Z) (S : Z.Sub) :=
  z.height (f.preimage S).zone - z.height X.num

theorem charge_spell {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective) (S : Z.Sub) :
    z.charge f S ≤ z.charge g S := by
  have h := z.segment_rule p e (le_top (a := S)) (r.image_preimage ⊤)
  rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at h
  exact h

theorem charge_difference {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective)
    {S L : Z.Sub} (h : S ≤ L) (U : Z.Sub) :
    z.height (g.preimage L).zone - z.height (g.preimage U).zone ≤
      z.height (f.preimage L).zone - z.height (f.preimage U).zone +
      (z.charge g S - z.charge f S) := by
  have a := z.segment_rule p e h (r.image_preimage L)
  have b := z.charge_spell p e r U
  rw [inf_eq_left.mpr (f.preimage_mono h)] at a
  unfold charge at *
  linarith

theorem less_increment {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective)
    (a : A ⟶ₕ Z) (S : Z.Sub) :
    z.charge (a.copair g) S - z.charge g S ≤ z.charge (a.copair f) S - z.charge f S := by
  let j := (Hom.fst A X).pair (i.comp (Hom.snd ..))
  let K := (a.copair f).preimage S
  let L := (⊥ : A.Sub).prod (g.preimage S)
  have both : K ⊓ j.preimage L = (⊥ : A.Sub).prod (f.preimage S) := by
    ext x
    simp [j,K,L,← e]
    by_cases h : x.fst = 0 <;> simp [h]
  have spread : j.image K ⊔ L = (a.copair g).preimage S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Hom.image_le,← Hom.preimage_comp]
      have sq : (a.copair g).comp j = a.copair f := by
        ext; simp [j,← e]
      rw [sq]
    · intro _ x hx
      simp [L] at hx
      simpa [hx.1] using hx.2
    · intro _ x hx
      obtain ⟨y,hy⟩ := r (g x.snd)
      have m : x.fst.pair y ∈ₕ K := by simpa [K,hy] using hx
      refine Sub.mem_sup.mpr ⟨_, j.mem_image_of_mem m, x - j (x.fst.pair y), ?_, by abel⟩
      have h : g (i y) = g x.snd := by rwa [← Hom.comp_apply,e]
      simp [L,j,h]
  have h := z.spell_rule (show Spell j from .pair (.fst ..) (.comp p (.snd ..))) K L
  have ph {w v} (u : z.C.Zone w) (v' : z.C.Zone v) :
      z.height (u.prod v') = z.height u + z.height v' := z.Q.ht_prod ..
  rw [both,spread] at h
  change z.height (((⊥ : A.Sub).zone).prod _) + _ ≤
    z.height ((a.copair f).preimage S).zone + z.height (((⊥ : A.Sub).zone).prod _) at h
  rw [ph,ph] at h
  unfold charge
  rw [show (A ×ₕ X).num = A.num.prod X.num from rfl,
    show (A ×ₕ Y).num = A.num.prod Y.num from rfl,ph,ph]
  linarith

variable {f : X ⟶ₕ Z}

theorem total_columns (r : f.Surjective) (b : Y ⟶ₕ Z) :
    (b.copair f).Surjective := by
  intro _ x
  obtain ⟨y,h⟩ := r x
  exact ⟨El.pair 0 y,by simp [h]⟩

def increment (f : X ⟶ₕ Z) (S : Z.Sub) (a : A ⟶ₕ Z) :=
  z.charge (a.copair f) S - z.charge f S

theorem increment_copair (r : f.Surjective) (S : Z.Sub) (a : A ⟶ₕ Z) (b : Y ⟶ₕ Z) :
    z.increment f S (a.copair b) ≤ z.increment f S a + z.increment f S b := by
  have d := z.less_increment (g := b.copair f)
    (.pair (.zero X Y) (.id _)) (by ext; simp) r a S
  have i : z.charge ((a.copair b).copair f) S ≤ z.charge (a.copair (b.copair f)) S :=
    z.charge_spell
      (.pair (.comp (.fst ..) (.fst ..))
        (.pair (.comp (.snd ..) (.fst ..)) (.snd ..)))
      (by ext; simp [add_assoc]) (z.total_columns r _) S
  unfold increment
  linarith

open ScaleSeq

set_option maxHeartbeats 4000000 in
theorem increment_stripe {n} (r : f.Surjective) (S : Z.Sub)
    (a : Fin (n+1) → (A ⟶ₕ Z))
    (h : ∀ i, (z.increment f S (a i)).val ≤ₐ[Ej 12] 0) :
    (z.increment f S (stripe a)).val ≤ₐ[Ej 12] 0 := by
  induction n with
  | zero => exact h 0
  | succ _ ih =>
    let b := stripe (fun i => a i.succ)
    have h' : (z.increment f S b).val ≤ₐ[Ej 12] 0 := ih _ (fun i => h i.succ)
    change (z.increment f S ((a 0).copair b)).val ≤ₐ[Ej 12] 0
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toSettings
     have q3 := @instNeZeroNatHAdd_1 (qi1 + 1) _ (@Nat.instNeZeroSucc 0)
     let q4 := Scale.R.val (increment z f S (Hom.copair (a 0) b))
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Scale.R.val (increment z f S b)
     let q9 := Tropic.Step.one q7
     let q10 := q4 - 0
     let q11 := max q10 0
     let q12 := Tropic.Op.sub q7 q11 (Tropic.Step.zero q7)
     let q13 := Tropic.Op.sub q7 q11 q10
     let q14 := Scale.R.val (increment z f S (a 0))
     let q15 := max (q14 - 0) 0
     let q16 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (q8 - 0) 0) fun h => q9) (Tropic.fork q7 2 (fun h => q11) fun h => q4)) (Tropic.fork q7 5
                                        (Tropic.fork q7 4 (fun h => q12) fun h => q8) (Tropic.fork q7 6 (fun h => q8 - 0) fun h => Tropic.Step.zero q7))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h => Tropic.Op.sub q7 (max
       (q8 - 0) 0) (q8 - 0)) fun h => q10) (Tropic.fork q7 10 (fun h => q13) fun h => q14)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q14 + q8) fun h => Tropic.Op.sub q7 q4 (q14 + q8)) (Tropic.fork q7 14 (fun h => q14 - 0)
       (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q15 (q14 - 0)) fun h => q15)))) }
     have q17 := Tropic.spot_intro q7 q16 7 (Tropic.Step.zero q7) 23 rfl rfl
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 6 (q8 - 0) 23 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q7 q16 5 q8 23 rfl rfl) (Tropic.Op.subRow q7 q8 (Tropic.Step.zero q7))
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 8 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 (q8 - 0) 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 0 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))
     have q20 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q21 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
     have q22 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q17 q21)
     have q24 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q7 q16 8 _ 23 rfl rfl) (@Tropic.Op.maxX q7 _ _)
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 10 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (Tropic.Op.subRow q7 q11 q10)
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q10 _ (@Tropic.spot_intro q7 q16 9 q10 23 rfl rfl) _ _ q17 q4 _ (@Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 _))) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q12 _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) _ _ q17 q11 _ (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (@Tropic.Op.subRow q7 q11 _))) _
       (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 q14 _ (@Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 5 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 12 _ 23 rfl rfl) rfl) _
       (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 13 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 12 _ 23 rfl rfl) q4 _ (@Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) (@Tropic.Op.subRow q7 q4 _)))
     have q30 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
     have q31 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
     have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q17 q31) 2
     have q34 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q7 q16 _ (@Tropic.Lin.radd q7 q16 q12 _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) _ _ q17 q11 _ (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl)
       (@Tropic.Op.subRow q7 q11 _)))
     have q35 := Tropic.Lin.ofGood _ _ false q11 false _ _ q17 rfl
     have q41 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     let q42 := q2.bar
     have q43 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q42 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q44 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q42 q9 (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q43)
     have q52 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 12) q9 q15) (@Iff.refl _) (h 0)
     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 14 _ 23 rfl rfl) _ _ q17 q14 _ (Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) (@Tropic.Op.subRow q7 q14 _)) _ (@Tropic.Lin.rzNeg q7 q16 _
       (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 15 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 14 _ 23 rfl rfl) q15 _ (Tropic.spot_intro q7 q16 16 q15 23 rfl rfl) (@Tropic.Op.subRow q7 q15 _)))
     have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q54) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q17 q21)
     have q57 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q7 q16 15 _ 23 rfl rfl) (@Tropic.Op.maxX q7 _ _)
     let q65 := Tropic.Step.two q7
     have q69 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.radd q7 q16 q10 _ (Tropic.spot_intro q7 q16 9 q10 23 rfl rfl) _ _ q17 q4 _ (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl)
       (@Tropic.Op.subRow q7 q4 _)) _ (@Tropic.Lin.rzNeg q7 q16 _ q27))
     have q70 := Tropic.Lin.plus _ _ _ _ _ q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q17 rfl)
     have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q16 9 q10 23 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) (Tropic.Op.subRow q7 q4 (Tropic.Step.zero q7))
     have q82 := Tropic.Lin.rzPlus _ _ _ q81 _ (@Tropic.Lin.rzPlus q7 q16 _ (@Tropic.Lin.rzNeg q7 q16 _ q27) _ (@Tropic.Lin.radd q7 q16 q12 _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) _ _ q17 q11 _
       (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (@Tropic.Op.subRow q7 q11 _)))
     have q83 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q17 rfl) 2
     have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q82) _ q83
     have q101 := Tropic.spot_intro q7 q16 13 (Tropic.Op.sub q7 q4 (q14 + q8)) 23 rfl rfl
     have q102 := @Iff.mp (q4 ≤ Scale.R.val (increment z f S (a 0) + increment z f S b)) (Tropic.Good q7 true true (Tropic.Op.sub q7 q4 (q14 + q8))) (@Tropic.Op.leSub q7 q4 _) (@Iff.mp _ _ (@RTrop.le _ _ _)
       (@increment_copair z X _ Z A f r S _ b))
     have q122 := Tropic.spot_intro q7 q16 0 (max (q8 - 0) 0) 23 rfl rfl
     have q123 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 12) q9 (max (q8 - 0) 0)) (@Iff.refl _) h'
     have q124 := Tropic.checked q7 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
     have q126 := fun (q1 : ¬AlmostLE (Ej 12) q4 0) => have q40 := (fun (q39 : ¬Tropic.Cmp q7 (Ej 12) q9 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 :);
       have q47 := (fun (q33 : ¬Tropic.Good q7 false false q13) => have q36 := (Tropic.Op.maxComp q7 q10 (Tropic.Step.zero q7) q33 :); have q37 := (Tropic.Lin.ofGood _ _ false q11 false _ _
       (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q35 (Tropic.Pack.spot (Nat.pow 23 4)) q37 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot
       (Nat.pow 23 2)) (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q45 :) :);
       have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q16 10 q13 23 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q32
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q49 :); have q64 := (fun (q62 : Tropic.Good q7 false false q12) => Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 23 2))
       (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4)))) (@Tropic.Lin.plus q7 q16 _ q11 _ q34 _ (@Tropic.Lin.plus q7 q16 _ q11 _ q35 _ (@Tropic.Lin.ofGood q7 q16 _ q11 _ q12 _
       (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q62))) 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q45 :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 1 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl)
       (Classical.byContradiction q40) q44 (Tropic.Mag.rootMark q7 (Ej 12)) :); have q74 := (fun (q72 : Tropic.Cmp q7 q65 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q72 q45 (Classical.byContradiction q47) :);
       have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 10 q13 23 rfl rfl) q74 :); have q78 := (fun (q68 : ¬Tropic.Cmp q7 q65 q11 q4) => have q71 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) q68 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q71 (Tropic.Pack.spot (Nat.pow 23 10)) q75 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot
       (Nat.pow 23 2)) (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q76) 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q45 :) :);
       have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) (Classical.byContradiction q78) q45 (Tropic.Mag.twoMark q7 (Ej 12)) :);
       have q86 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q45 :); have q88 := (fun (q85 : Tropic.Cmp q7 q65 q4 q13) => Tropic.Step.cmp_link _ _ _ _ q85 q86 (Classical.byContradiction q47) :);
       have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q16 10 q13 23 rfl rfl) q88 :); have q93 := (fun (q80 : ¬Tropic.Cmp q7 q65 q4 q12) => have q90 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q80 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q90 :); (Tropic.Lin.finish q7 q16 false q4 true
       (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q91) 0
       (@Tropic.checked q7 q16 _ 23 rfl rfl) q86 :) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 3 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) (Classical.byContradiction q93) q86
       (Tropic.Mag.twoMark q7 (Ej 12)) :); have q98 := (fun (q51 : Tropic.Promo q7 true q12 q14) => have q60 := (fun (q53 : ¬Tropic.Promo q7 true q14 q15) => have q56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q16 16 q15 23 rfl rfl) q53 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q56 (Tropic.Pack.spot (Nat.pow 23 15)) q57 :); (Tropic.Lin.finish q7 q16 true q14 true
       (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot
       (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q58) 0
       (@Tropic.checked q7 q16 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q51) :) :); have q61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q60) :); have q66 := (Tropic.Step.cmp_link _ q65 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q51) q64 :); have q95 := (Tropic.Mag.plus _ _ _ _ q94 _ (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ q65 q12 _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q14 _
       (Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q64 (Tropic.Mag.twoMark q7 (Ej 12))) _ (@Tropic.Mag.weak q7 q16 _ q65 q14 _ (Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) q15 _
       (Tropic.spot_intro q7 q16 16 q15 23 rfl rfl) q61 q66 (Tropic.Mag.twoMark q7 (Ej 12)))) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q67 _ q79) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q16 16 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q16 1 q9 23 rfl rfl) q52 (Tropic.Step.cmp_link _ q65 _ _ q61 q66) _ q96 (@Tropic.checked q7 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :);
       have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q16 11 q14 23 rfl rfl) q98 :); have q111 := (fun (q106 : Tropic.Good q7 true true q12) => have q107 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q7 q10
       (Tropic.Step.zero q7)) q106 :); have q108 := (Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q35
       (Tropic.Pack.spot (Nat.pow 23 4)) q108 :); (Tropic.Lin.finish q7 q16 false q11 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q16 2 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))))
       (Tropic.Lin.plus _ _ _ _ _ q34 _ q109) 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q45 :) :); have q113 := (fun (q26 : ¬Tropic.Promo q7 true q12 q8) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q7 q16 5 q8 23 rfl rfl) q26 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q101 q102) :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q99 _ q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q30 _ q50) _ q104 :); (Tropic.Lin.finish q7 q16 true q12 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
       (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))))) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) q105 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q111 :) :); have q114 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q113) :);
       have q116 := (fun (q5 : ¬Tropic.Promo q7 true q8 (max (q8 - 0) 0)) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q16 0 _ 23 rfl rfl) q5 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 0))) q23 (Tropic.Pack.spot (Nat.pow 23 8)) q24 :); (Tropic.Lin.finish q7 q16 true q8 true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro q7 _ 5 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q7 q16 _ 23 rfl rfl) q114 :) :); have q117 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q116) :);
       have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :); have q119 := (Tropic.Step.cmp_link _ q65 _ _ q117 (Tropic.Step.cmp_link _ q65 _ _ q118 q64) :); have q120 := (Tropic.Mag.plus _ _ _ _ q94 _
       (@Tropic.Mag.plus q7 q16 _ _ (@Tropic.Mag.weak q7 q16 _ q65 q12 _ (Tropic.spot_intro q7 q16 4 q12 23 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 5 q8 23 rfl rfl) q118 q64 (Tropic.Mag.twoMark q7 (Ej 12))) _
       (@Tropic.Mag.weak q7 q16 _ q65 q8 _ (Tropic.spot_intro q7 q16 5 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 0 _ 23 rfl rfl) q117 (Tropic.Step.cmp_link _ q65 _ _ q118 q64) (Tropic.Mag.twoMark q7 (Ej 12)))) :);
       have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q67 _ q79) _ q120 :); have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ q122 _ _ (Tropic.spot_intro q7 q16 1 q9 23 rfl rfl) q123 q119 _ q121 q124 :);
       (Tropic.Mag.finish _ _ q125 :)
     exact Classical.byContradiction q126)

end Plates
end OAI.NumberTheory.RankCircuits.Square
