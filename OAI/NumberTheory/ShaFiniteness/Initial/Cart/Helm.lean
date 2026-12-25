-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Charge
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Price
public import OAI.NumberTheory.EllipticRank.Rebase.Replace

/-!
# Rectangular Helm bound

Enhance OAI.NumberTheory.EllipticRank.Rebase.Replace: each individual column has
negligible charge increment, by replacing at the exhausted cart position.
Hence so does the whole row by diminishing increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open ScaleSeq SaleRow

variable {n : ℕ}

section

variable {G : Scale} {κ : Sig G} {C : HX G κ}
  {X Y Z : C.Obj} {V : X.Sub} {W : Z.Sub}

private theorem columns_inside (f : Fin (n+1) → (X ⟶ₕ Z)) (h : ∀ i, (f i).image V ≤ W) :
    (stripe f).image (cut n V) ≤ W := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change ((f 0).copair (stripe (fun i => f i.succ))).image (V.prod (cut n V)) ≤ W
    rw [Hom.image_le_iff]
    intro x hx
    obtain ⟨a,b⟩ := Sub.mem_prod.mp hx
    rw [Hom.copair_apply]
    exact W.add_mem (Hom.map_mem (h 0) a) (Hom.map_mem (ih _ (fun _ => h _)) b)

private theorem both_inside {U : Y.Sub} {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z}
    (h : f.image V ≤ W) (e : g.image U = W) :
    (f.copair g).image (V.prod U) = W := by
  subst W
  apply le_antisymm
  · rw [Hom.image_le_iff]
    intro a b
    obtain ⟨x,y⟩ := Sub.mem_prod.mp b
    rw [Hom.copair_apply]
    exact (g.image U).add_mem (Hom.map_mem h x) (g.mem_image_of_mem y)
  · intro _ z m
    obtain ⟨y,u,rfl⟩ := Hom.mem_image.mp m
    exact Hom.mem_image.mpr ⟨El.pair 0 y, by simp [u], by simp⟩

end

namespace Plates
variable (z : Plates true)

theorem zips_flat {w} {U : z.C.Zone w} (h : z.height U = 0) (n : ℕ) :
    z.height (zips U n) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    calc
      _ = z.height U + z.height (zips U n) := z.Q.ht_prod ..
      _ = 0 := by rw [h,ih,add_zero]

variable [Rooted z] [z.G.Small Quota] {c : Quote} {f : z.Cart}

theorem increment_le_replace (hs : z.Live c.s) (hy : z.Wide c.y)
    {i : Quota} (e : f i = 0) (A) :
    z.increment (z.emitCart c f) (z.restrict ⊥ c.s.mu) (z.column c.s c.x A) ≤
      z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥ := by
  have sur := z.total_columns (z.emitCart_surj _ f hs hy) (z.column c.s c.x A)
  let g := z.replace f i A
  have on : (z.emitCart c g).comp
      ((Hom.single _ i).pair 0) = z.column c.s c.x A := by
    have k := z.emitCart_one c (z.replace f i A) i
    rw [z.replace_self] at k
    ext x
    simpa [g,row,toll,column] using Hom.congr k (x.pair 0)
  have off := z.emitCart_replace hs e A
  have k := z.charge_spell (g := z.emitCart c g)
    (.add (.comp (.pair (.single (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets (Quote.x c)) J) _ i) (.zero ..)) (.fst ..))
      (.comp (plugSpell _ _ i) (.snd ..)))
    (by ext x; simp [← on, ← off, g]) sur (z.restrict ⊥ c.s.mu)
  refine (sub_le_sub k (le_refl (z.charge (z.emitCart c f) (z.restrict ⊥ c.s.mu)))).trans ?_
  rw [charge,charge,sub_sub_sub_cancel_right]
  exact le_rfl

def incrementN (c : Quote) (f : z.Cart) (A : Fin (n+1) → z.branch) :=
  z.increment (z.emitCart c f) (z.restrict ⊥ c.s.mu) (stripe (fun i => z.column c.s c.x (A i)))

theorem incrementN_sat (hs : z.Live c.s) (hy : z.Wide c.y)
    (sat : z.Saturated c f) {A : Fin (n+1) → z.branch} (a : ∀ i, z.Buys c (A i)) :
    (z.incrementN c f A).val ≤ₐ[Ej 12] 0 := by
  obtain ⟨_,j,e,k⟩ := sat
  refine z.increment_stripe (z.emitCart_surj _ _ hs hy) _ _ ?_
  intro i
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := Ej 12
   let q3 := z.toSettings
   let q4 := Scale.R.val (increment z (emitCart z c f) (Sheets.restrict z.toSheets ⊥ (Slot.mu (Quote.s c))) (column z (Quote.s c) (Quote.x c) (A i)))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.zero q6
   let q8 := q4 - 0
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q6 q9 q8
   let q11 := Tropic.Op.sub q6 q9 q7
   let q12 := costCart z c (Params.replace z.toParams f j (A i)) ⊥
   let q13 := Scale.R.val q12
   let q14 := Tropic.Op.sub q6 q4 (q13 - Scale.R.val (costCart z c f ⊥))
   let q15 := max (q13 - Scale.R.val (costCart z c f ⊥)) 0
   let q16 := Tropic.Step.one q6
   let q17 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q4) (Tropic.fork q6 3 (fun h => q10) fun h => q9))) (Tropic.fork q6 7
     (Tropic.fork q6 5 (fun h => q11) (Tropic.fork q6 6 (fun h => q14) fun h => q13 - Scale.R.val (costCart z c f ⊥))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 q15 (q13 - Scale.R.val (costCart z c f ⊥))) (Tropic.fork q6 9 (fun h => q15)
     fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl) (Tropic.Op.subRow q6 q4 q7)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q17 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q14 _ (@Tropic.spot_intro q6 q17 6 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q4 _ (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl) (@Tropic.Op.subRow q6 q4 _)) _
     (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q15 _ (@Tropic.spot_intro q6 q17 9 q15 23 rfl rfl) (@Tropic.Op.subRow q6 q15 _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q11 _ (@Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl)
     (@Tropic.Op.subRow q6 q9 q7))) _ q21
   have q23 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   have q24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q7)
   have q25 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q24
   have q26 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q25 2
   have q28 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q11 _ (@Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 _
     (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 q7)))
   have q29 := Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) rfl
   have q34 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q35 := q3.bar
   have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q35 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q37 := Tropic.Step.cmp_link q6 (Scale.v q3.r) q35 q16 (And.left q34) (Tropic.Step.cmp_z _ _ _ _ q36)
   have q44 := @Iff.mp (q4 ≤ Scale.R.val (q12 - costCart z c f ⊥)) (Tropic.Good q6 true true q14) (@Tropic.Op.leSub q6 q4 _) (@Iff.mp _ _ (@RTrop.le _ _ _) (@increment_le_replace z qi1 qi2 c f hs hy j e _))
   have q45 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q17 6 q14 23 rfl rfl) q44
   have q47 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q16 q15) (@Iff.refl _) (k _ (a i))
   let q51 := Tropic.Step.two q6
   have q55 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) rfl
   have q56 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q9 _ (@Tropic.Lin.rzPlus q6 q17 _ q18 _ (@Tropic.Lin.rzNeg q6 q17 _ q19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q55
   have q67 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rzNeg q6 q17 _ q19) _ (@Tropic.Lin.radd q6 q17 q11 _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 _
     (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 q7)))
   have q68 := Tropic.Lin.ofGood _ _ false q4 true _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) rfl
   have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q68 2
   have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q67) _ q69
   have q86 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) (@Tropic.Op.maxX q6 _ q7)
   have q97 := fun (q1 : ¬AlmostLE q2 q4 0) => have q33 := (fun (q32 : ¬Tropic.Cmp q6 q2 q16 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q32) :); have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q37 :); have q40 := (fun
     (q27 : ¬Tropic.Good q6 false false q10) => have q30 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) (Tropic.Op.maxComp q6 q8 q7 q27) :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 23 1)) q29 (Tropic.Pack.spot (Nat.pow 23 5)) q30 :); (Tropic.Lin.finish q6 q17 false q9 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 5))))
     (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
     (Tropic.spot_intro q6 q17 3 q10 23 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q42 :); have q50 := (fun (q48 : Tropic.Good q6 false false q11) =>
     Tropic.Lin.finish q6 q17 false q9 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
     (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 5)))) (@Tropic.Lin.plus q6 q17 _ q9 _ q28 _
     (@Tropic.Lin.plus q6 q17 _ q9 _ q29 _ (@Tropic.Lin.ofGood q6 q17 _ q9 _ q11 _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q48))) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q38 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q17 10 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Classical.byContradiction q33) q37 (Tropic.Mag.rootMark q6 q2) :); have q60 := (fun (q58 : Tropic.Cmp q6 q51 q9 q10) =>
     Tropic.Step.cmp_link _ _ _ _ q58 q38 (Classical.byContradiction q40) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q10 23 rfl rfl) q60 :); have q64 := (fun (q54 : ¬Tropic.Cmp q6 q51 q9 q4) =>
     have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl) q54 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q57 (Tropic.Pack.spot (Nat.pow 23 3)) q61 :);
     (Tropic.Lin.finish q6 q17 false q9 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))))
     (Tropic.Lin.plus _ _ _ _ _ q56 _ q62) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q38 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl)
     (Classical.byContradiction q64) q38 (Tropic.Mag.twoMark q6 q2) :); have q72 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q38 :); have q74 := (fun (q71 : Tropic.Cmp q6 q51 q4 q10) =>
     Tropic.Step.cmp_link _ _ _ _ q71 q72 (Classical.byContradiction q40) :); have q75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 3 q10 23 rfl rfl) q74 :); have q79 := (fun (q66 : ¬Tropic.Cmp q6 q51 q4 q11) =>
     have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q66 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q75 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 5))) q76 :); (Tropic.Lin.finish q6 q17 false q4 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 4)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q70 _ q77) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q72 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl)
     (Classical.byContradiction q79) q72 (Tropic.Mag.twoMark q6 q2) :); have q84 := (fun (q46 : Tropic.Promo q6 true q11 q15) => have q52 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) q50 :);
     have q81 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 9 q15 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) q50 (Tropic.Mag.twoMark q6 q2) :);
     have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q53 _ q65) _ (Tropic.Mag.plus _ _ _ _ q80 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 9 q15 23 rfl rfl) _ _
     (Tropic.spot_intro q6 q17 10 q16 23 rfl rfl) q47 q52 _ q82 (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 9 q15 23 rfl rfl) q84 :);
     have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q85 (Tropic.Pack.spot (Nat.pow 23 8)) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) q45 _ q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q23 _ q43) _ q88 :); have q95 := (fun (q90 : Tropic.Good q6 true true q11) => have q91 := (Tropic.Step.sign_zero _ q11
     (Tropic.Op.maxY q6 q8 q7) q90 :); have q92 := (Tropic.Lin.ofGood _ _ false q9 false _ _ (Tropic.spot_intro q6 q17 5 q11 23 rfl rfl) q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q29 (Tropic.Pack.spot
     (Nat.pow 23 5)) q92 :); (Tropic.Lin.finish q6 q17 false q9 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q17 4 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q93) 0
     (@Tropic.checked q6 q17 _ 23 rfl rfl) q38 :) :); (Tropic.Lin.finish q6 q17 true q11 true (Tropic.Pack.spot (Nat.pow 23 5)) (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))))
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 8))))) q89 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q95 :)
   exact Classical.byContradiction q97)

end Plates

namespace Span
variable {z : Plates true} (b : Span z)

/-- Inside the upper end of a span: row inputs reduced to zero output. -/
def helmN (c : Quote) (A : Fin (n+1) → z.branch) :=
  (z.rowN c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
    (cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)

variable [Rooted z] [z.G.Small Quota] {c : Quote} {A : Fin (n+1) → z.branch}

theorem helmN_cart (hs : z.Live c.s) (hx : z.Width c.x) (hy : z.Wide c.y)
    (f : z.Cart) (a : ∀ i, z.CheapB (A i)) :
    z.height (b.helmN c A).zone ≤
      z.costCart c f b.L - z.costCart c f b.U + z.incrementN c f A := by
  let g := (stripe (fun i => z.column c.s c.x (A i))).copair (z.emitCart c f)
  refine le_trans ?_ (z.charge_difference (g := g)
    (.pair (.zero ..) (.id _)) (by ext; simp [g])
    (z.emitCart_surj _ _ hs hy) (z.restrict_mono bot_le _) _)
  let B := (cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)
  have im : (z.rowN c.s c.x c.y A).image B = z.restrict b.U c.s.mu := by
    refine both_inside (columns_inside _ ?_) (b.syncU.ev_eq hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := z.toParams
                                                                             let q3 := q2.toSettings
                                                                             let q4 := Scale.v q3.sharp
                                                                             have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                             let q8 := Tropic.Step.two q7
                                                                             let q9 := Params.floorWide q2
                                                                             let q10 := Tropic.Step.one q7
                                                                             let q11 := Tropic.Op.sub q7 q9 q10
                                                                             let q12 := Slot.mu (Quote.s c) - Quote.y c
                                                                             let q13 := max q12 0
                                                                             let q14 := Slot.t (Quote.s c)
                                                                             let q15 := q14 * Slot.ell (Quote.s c)
                                                                             let q16 := Tropic.Step.zero q7
                                                                             let q17 := Tropic.Op.sub q7 q13 q16
                                                                             let q18 := Tropic.Op.sub q7 q9 (Quote.y c)
                                                                             let q19 := HB.ell (Slot.I (Quote.s c))
                                                                             let q20 := Tropic.Op.sub q7 q10 q19
                                                                             let q21 := Params.slotCap q2
                                                                             let q22 := Tropic.Op.sub q7 q14 q21
                                                                             let q23 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                                             have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q25 := Tropic.Op.sub q7 (Scale.v ⊥) q23
                                                                             let q26 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q17) fun h => q16)
                                                                                                                (Tropic.fork q7 2 (fun h => q13) (Tropic.fork q7 3 (fun h => q12) fun h => Quote.y c))) (Tropic.fork q7 7 (Tropic.fork q7 5
                                                                                                                (fun h => q15) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q13 q12) fun h => q18)) (Tropic.fork q7 8 (fun h => q9)
                                                                                                                (Tropic.fork q7 9 (fun h => q20) fun h => q19)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q10)
                                                                               fun h => q11) (Tropic.fork q7 13 (fun h => q22) (Tropic.fork q7 14 (fun h => q21) fun h => q14))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
                                                                               Tropic.Step.cost q7 q21) (Tropic.fork q7 17 (fun h => q23) fun h => 2)) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2) (Tropic.fork q7 20 (fun h =>
                                                                               Scale.v ⊥) fun h => q25)))) }
                                                                             have q27 := Tropic.spot_intro q7 q26 4 (Quote.y c) 23 rfl rfl
                                                                             have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q7 q26 5 q15 23 rfl rfl) (Tropic.Op.subRow q7 q15
                                                                               (Quote.y c))
                                                                             have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q26 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 3 q12 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q12)
                                                                             have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q29
                                                                             have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 7 q18 23 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) (Tropic.Op.subRow q7 q9
                                                                               (Quote.y c))
                                                                             have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q20 _ (@Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) q19 _
                                                                               (@Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q19))) _ (@Tropic.Lin.rzNeg q7 q26 _
                                                                               (@Tropic.Lin.radd q7 q26 q11 _ (@Tropic.spot_intro q7 q26 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) q9 _
                                                                               (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                                                             have q33 := Tropic.Lin.rzPlus _ _ _ q30 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
                                                                             have q36 := fun (q34 : ¬Tropic.Good q7 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q16 q19) (HB.ell_pos (Slot.I
                                                                               (Quote.s c))) (Tropic.Step.sign_cover _ _ q34)
                                                                             have q37 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) (Classical.byContradiction q36)
                                                                             have q39 := @Iff.mp _ (¬Tropic.Cmp q7 q21 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                             let q40 := Scale.v q3.u
                                                                             let q41 := q3.bar
                                                                             have q42 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q41 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                             have q43 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q41 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                                             have q46 := fun (q44 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))
                                                                               (Tropic.Step.of_zero q7 q14 true q44)
                                                                             have q49 := fun (q47 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q16 q19) (HB.ell_pos (Slot.I
                                                                               (Quote.s c))) (Tropic.Step.of_zero q7 q19 true q47)
                                                                             have q50 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q26 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 5 q15 23 rfl rfl) rfl (Tropic.Step.prod_nz q7 q14 q19 q15 rfl q46 q49)
                                                                             have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q26 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q21)
                                                                             have q52 := Tropic.Mag.ofUnit _ _ q21 _ q50
                                                                             have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q21 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                             have q54 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q26 14 q21 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q21)
                                                                               (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q7 q21)
                                                                             have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q26 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
                                                                             have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q20 _ (@Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) q19 _
                                                                               (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q19))) 2
                                                                             have q58 := Tropic.spot_intro q7 q26 20 (Scale.v ⊥) 23 rfl rfl
                                                                             have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 21 q25 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 17 q23 23 rfl rfl) _ _ q58 (Tropic.Op.subRow q7
                                                                               (Scale.v ⊥) q23)
                                                                             have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 _ _ (@Tropic.spot_intro q7 q26 19 _ 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q26 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q59
                                                                             have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57) _ q60
                                                                             have q64 := fun (q62 : ¬Tropic.Good q7 true false q20) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _
                                                                               (@Tropic.Op.leSub q7 q10 q19) (@Tropic.Step.sign_cover q7 q20 q62))
                                                                             have q65 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) (Classical.byContradiction q64)
                                                                             have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q65 2
                                                                             have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q61) _ q66
                                                                             have q68 := Tropic.spot_intro q7 q26 19 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 23 rfl rfl
                                                                             have q69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
                                                                             have q71 := @Iff.mp _ (Tropic.Good q7 false false q25) (Tropic.Op.eqSub q7 (Scale.v ⊥) q23) rfl
                                                                             have q72 := Tropic.Lin.ofGood q7 q26 true q19 true q25 (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.spot_intro q7 q26 21 q25 23 rfl rfl)
                                                                               (Tropic.Step.of_zero _ _ true q71)
                                                                             have q76 := fun (q55 : ¬Tropic.Promo q7 true q19 q23) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 17 q23 23 rfl rfl) q55 :);
                                                                               have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q72 :);
                                                                               have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q68 q69) _ q73 :);
                                                                               (Tropic.Lin.finish q7 q26 true q19 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                  (Tropic.Pack.spot (Nat.pow 23 11)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                                  (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q74) 1
                                                                                  (@Tropic.checked q7 q26 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q16 q19) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                                                                             have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                                                             have q78 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q26 17 q23 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) (@And.left _ _
                                                                               (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q8 _ _ q77 q49) (Tropic.Mag.twoMark q7 q21)
                                                                             have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q51) _ (Tropic.Mag.plus _ _ _ _ q54 _ q78)
                                                                             have q80 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 17 q23 23 rfl rfl) q77 q49
                                                                               (Tropic.Mag.twoMark q7 q21)
                                                                             have q83 := @Iff.mp _ (¬Tropic.Cmp q7 q40 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                             have q87 := fun (q82 : Tropic.Cmp q7 q8 q9 q19) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) q82 (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q21) :); have q85 := (Tropic.Mag.plus _ _ _ _ q78 _
                                                                               (Tropic.Mag.plus _ _ _ _ q80 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) q39 q43 _ q85 (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :)
                                                                             have q88 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) q87
                                                                             have q89 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q9 _ q32) (Tropic.Pack.spot (Nat.pow 23 10)) q88
                                                                             have q92 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q20 _ (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) q19 _
                                                                               (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q19)))
                                                                             have q94 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q26 10 q19 23 rfl rfl) (Classical.byContradiction q36)
                                                                             have q98 := fun (q96 : Tropic.Good q7 true true q20) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _
                                                                               (@Tropic.Op.leSub q7 q10 q19) q96)
                                                                             have q100 := fun (q91 : ¬Tropic.Cmp q7 q8 q20 q10) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) q91 :);
                                                                               have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q93 (Tropic.Pack.spot (Nat.pow 23 10)) q94 :);
                                                                               (Tropic.Lin.finish q7 q26 true q20 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10))))
                                                                                  (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q98 :)
                                                                             have q104 := fun (q101 : Tropic.Good q7 false false q20) => have q102 := (@Iff.mpr _ (Tropic.Good q7 true true q20) (Tropic.Op.leSub q7 q10 q19)
                                                                               (Tropic.Step.of_zero _ _ true q101) :); (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt (Quote.s c)) q102 :)
                                                                             have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl)
                                                                               (Classical.byContradiction q100) q104 (Tropic.Mag.twoMark q7 q21)
                                                                             have q108 := fun (q90 : Tropic.Cmp q7 q8 q9 q20) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q21) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                               (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) q39 q43 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106)
                                                                               (@Tropic.checked q7 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :)
                                                                             have q109 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) q108
                                                                             have q113 := fun (q81 : ¬Tropic.Cmp q7 q8 q9 q11) => have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q26 12 q11 23 rfl rfl) q81 :);
                                                                               have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q109 (Tropic.Pack.spot (Nat.pow 23 12)) q110 :);
                                                                               (Tropic.Lin.finish q7 q26 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12))
                                                                                  (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q111) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl)
                                                                                  (Tropic.Step.cmp_z _ _ _ _ q83) :)
                                                                             have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 12 q11 23 rfl rfl)
                                                                               (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q21)
                                                                             have q118 := fun (q115 : Tropic.Good q7 false false q11) => have q116 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10)
                                                                               (Tropic.Step.of_zero _ _ true q115) :); (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q116 :)
                                                                             have q122 := @Iff.mp _ (Tropic.Good q7 true true q22) (Tropic.Op.leSub q7 q14 q21) (@And.right _ _ (@And.right _ _ hs))
                                                                             have q123 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q26 13 q22 23 rfl rfl) q122
                                                                             have q127 := fun (q120 : ¬Tropic.Promo q7 true q14 q21) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 14 q21 23 rfl rfl) q120 :);
                                                                               have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q123 :);
                                                                               have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q26 _ q14 _ (@Tropic.Lin.radd q7 q26 q22 _ (@Tropic.spot_intro q7 q26 13 q22 23 rfl rfl) q21 _
                                                                               (Tropic.spot_intro q7 q26 14 q21 23 rfl rfl) q14 _ (Tropic.spot_intro q7 q26 15 q14 23 rfl rfl) (@Tropic.Op.subRow q7 q14 q21))) _ q124 :);
                                                                               (Tropic.Lin.finish q7 q26 true q14 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q7 q26 15 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q125 0
                                                                                  (@Tropic.checked q7 q26 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q16 q14) (Slot.t_pos (Quote.s c))) :)
                                                                             have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                                                             have q129 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q26 15 q14 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 14 q21 23 rfl rfl) q128 q46
                                                                               (Tropic.Mag.twoMark q7 q21)
                                                                             have q132 := fun (q38 : Tropic.Cmp q7 q8 q11 q15) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q26 12 q11 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 5 q15 23 rfl rfl) q38 q118 (Tropic.Mag.twoMark q7 q21) :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q114) _
                                                                               (Tropic.Mag.plus _ _ _ _ q119 _ q129) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q26 11 q10 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 8 q9 23 rfl rfl) q39 q43 _ (Tropic.Mag.plus _ _ _ _ q79 _ q130) (@Tropic.checked q7 q26 _ 23 rfl rfl) :);
                                                                               (Tropic.Mag.finish _ _ q131 :)
                                                                             have q133 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q26 5 q15 23 rfl rfl) q132
                                                                             have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q133
                                                                             have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q33) _ q134
                                                                             have q138 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q26 _ (@Tropic.Lin.radd q7 q26 q17 _ (@Tropic.spot_intro q7 q26 0 q17 23 rfl rfl) q16 _
                                                                               (@Tropic.spot_intro q7 q26 1 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q26 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q16)))
                                                                             have q139 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                                                             have q140 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q26 1 q16 23 rfl rfl) q139
                                                                             have q141 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q26 0 q17 23 rfl rfl) (Tropic.Op.maxY q7 q12 q16)
                                                                             have q142 := Tropic.Lin.plus q7 q26 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q140 (Tropic.Pack.spot (Nat.pow 23 0)) q141
                                                                             have q144 := fun (q137 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q26 true q13 false (Tropic.Pack.spot (Nat.pow 23 2))
                                                                               (Tropic.spot_intro q7 q26 2 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                                               (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot
                                                                               (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q142) 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q137
                                                                             have q146 := fun (q136 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q136 (Classical.byContradiction q144)
                                                                             have q147 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q26 2 q13 23 rfl rfl) q146
                                                                             have q150 := @Iff.mp _ (Tropic.Good q7 true true q18) (Tropic.Op.leSub q7 q9 (Quote.y c)) (@And.right _ _ hy)
                                                                             have q151 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q26 7 q18 23 rfl rfl) q150
                                                                             have q152 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q26 9 q20 23 rfl rfl) (Classical.byContradiction q64)
                                                                             have q153 := Tropic.Lin.plus q7 q26 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q151 (Tropic.Pack.spot (Nat.pow 23 9)) q152
                                                                             have q157 := fun (q155 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                                               (Tropic.Op.leSub q7 q9 q10) q155)
                                                                             have q159 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                               (@Tropic.spot_intro q7 q26 6 _ 23 rfl rfl) q5 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q147 (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 23 6))) q148 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q135 _ (Tropic.Lin.plus _ _ _ _ _ q149 _ q153) :);
                                                                               (Tropic.Lin.finish q7 q26 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                                  (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                                                  (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))
                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) q154 0 (@Tropic.checked q7 q26 _ 23 rfl rfl) q157 :)
                                                                             have q160 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q159) q118
                                                                             have q161 := Tropic.Step.of_zero _ q17 true (Tropic.Op.maxComp q7 q12 q16 q160)
                                                                             have q162 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q26 0 q17 23 rfl rfl) q161
                                                                             have q163 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
                                                                             have q164 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q26 1 q16 23 rfl rfl) q163
                                                                             have q165 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q162
                                                                             have q166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q26 0 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q26 1 q16 23 rfl rfl) _ _
                                                                               (Tropic.spot_intro q7 q26 2 q13 23 rfl rfl) (Tropic.Op.subRow q7 q13 q16)
                                                                             have q167 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q166) _ q165
                                                                             have q175 := fun (q1 : ¬AlmostLE q4 (Slot.mu (Quote.s c)) (Quote.y c)) => have q170 := (fun (q169 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _
                                                                               (@Iff.refl _) q169) :); have q173 := (fun (q168 : Tropic.Good q7 true true q13) => have q171 := (Tropic.Step.sign_zero _ _
                                                                               (Classical.byContradiction q144) q168 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) q43 q171 :) :);
                                                                               (Tropic.Lin.finish q7 q26 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q167 0
                                                                                  (@Tropic.checked q7 q26 _ 23 rfl rfl) q173 :)
                                                                             exact Classical.byContradiction q175)))
    intro i
    rw [Hom.image_le_iff]
    intro x m
    rw [Plates.column,Hom.neg_apply,Hom.comp_apply]
    exact Sub.neg_mem _ (Hom.map_mem (b.syncU.br hs (a i))
      (Hom.map_mem (b.syncU.ev hs hx) m))
  have d : z.height B.zone = 0 :=
    (z.Q.ht_prod _ _).trans ((congrArg₂ (· + ·) (z.zips_flat (b.syncU.flat_restrict _) n)
      (b.syncU.flat_restrict _)).trans (add_zero _))
  have k := z.segment_rule (g := g)
    (.pair (.fst ..) (.pair (.zero ..) (.snd ..)))
    (by ext; simp [g,Plates.rowN, Plates.emitCart, Plates.emitCols])
    (z.restrict_mono b.le _) im
  rw [d,sub_zero] at k
  exact k

set_option maxHeartbeats 4000000 in
/-- After normalizing by mass, through low scale.
As in OAI.NumberTheory.EllipticRank.Rebase.Replace. -/
theorem helmN_paid (hc : z.Client c) (pos : 0 < b.amount)
    (big : 1 ≼ₐ[Ej 12] b.amount.val) (paid : b.Paid c) (a : ∀ i, z.Buys c (A i))
    {v : z.G.R} (h : v ≤ z.height (b.helmN c A).zone) :
    (v / b.amount).val ≤ₐ[Slack 600000000] z.limit c := by
  obtain ⟨f,sat,p⟩ := paid
  have m := (Rooted.mesh (z := z)).law
  obtain ⟨x,y⟩ := m.width Rooted.roomy hc
  have g := h.trans (b.helmN_cart hc.1 x.width y f (fun i => m.cheap Rooted.roomy hc (a i)))
  have u : v / b.amount ≤ b.gain c f / b.amount + z.G.res c.floor +
      z.incrementN c f A / b.amount := by
    rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, ← add_div]
    exact div_le_div_of_nonneg_right g pos.le
  have fit : c.floor + 50 * z.target c ≤ z.limit c := by
    unfold Quote.floor Params.target Params.limit
    rw [sub_mul]
    linarith only [show 0 ≤ z.K0*c.s.self by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _
                                              let q2 := z.K0
                                              let q3 := Slot.self (Quote.s c)
                                              let q4 := q2 * q3
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Slot.t (Quote.s c)
                                              let q8 := q7 * Slot.ell (Quote.s c)
                                              let q9 := Slot.I (Quote.s c)
                                              let q10 := HB.b q9
                                              let q12 := Tropic.Step.zero q6
                                              have q14 := fun (q11 : ¬Tropic.Good q6 true false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q12 q7) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q11)
                                              let q16 := HB.ell q9
                                              have q18 := fun (q15 : ¬Tropic.Good q6 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 q12 q16) (HB.ell_pos q9) (Tropic.Step.sign_cover _ _ q15)
                                              have q19 := Tropic.Step.prod_sign q6 q7 q16 q8 rfl false false (Classical.byContradiction q14) (Classical.byContradiction q18)
                                              let q21 := Tropic.Op.inv q6 q10
                                              let q23 := HB.a q9
                                              let q24 := Tropic.Op.sub q6 q10 q23
                                              let q25 := Slot.mu (Quote.s c) / Slot.b (Quote.s c)
                                              let q26 := Slot.nu (Quote.s c)
                                              let q27 := Tropic.Op.sub q6 q25 q26
                                              have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q29 := 2 * Slot.a (Quote.s c)
                                              let q30 := Tropic.Op.sub q6 q10 q29
                                              let q31 := q7 * q26
                                              let q32 := Tropic.Op.sub q6 (q31 / 2) q3
                                              have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999999998)
                                              let q34 := Tropic.Op.sub q6 1000000000 q2
                                              let q35 := Tropic.Op.inv q6 2
                                              let q36 : (Tropic.Basis q6) := { base := 6000000007, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q27) fun h => q26) (Tropic.fork q6 2 (fun h => q25)
                                                                                 fun h => q24)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q23) fun h => q10) (Tropic.fork q6 6 (fun h => q29) fun h => q30))) (Tropic.fork q6 11
                                                (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q31 / 2) fun h => q31) (Tropic.fork q6 10 (fun h => q32) fun h => q3)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 1000000000) fun h =>
                                                Tropic.Step.one q6) (Tropic.fork q6 14 (fun h => q34) (Tropic.fork q6 15 (fun h => q2) fun h => q35)))) }
                                              have q37 := Tropic.spot_intro q6 q36 3 q24 6000000007 rfl rfl
                                              have q38 := Tropic.spot_intro q6 q36 4 q23 6000000007 rfl rfl
                                              have q39 := Tropic.spot_intro q6 q36 5 q10 6000000007 rfl rfl
                                              have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ q38 _ _ q39 (Tropic.Op.subRow q6 q10 q23)
                                              have q41 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) 2
                                              have q42 := Tropic.spot_intro q6 q36 6 q29 6000000007 rfl rfl
                                              have q43 := Tropic.Op.scaleMul q6 2 q23 q29 1 2 rfl (Tropic.Op.castRow q6 2)
                                              have q44 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q42 _ _ q38 _ _ q43)
                                              have q45 := Tropic.spot_intro q6 q36 7 q30 6000000007 rfl rfl
                                              have q46 := Tropic.Lin.radd _ _ _ _ q45 _ _ q42 _ _ q39 (Tropic.Op.subRow q6 q10 q29)
                                              have q47 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
                                              have q48 := @Iff.mp _ (Tropic.Good q6 true true q30) (Tropic.Op.leSub q6 q10 q29) (Params.b_le (Quote.s c))
                                              have q53 := fun (q51 : Tropic.Good q6 true true q24) => Iff.mp (Tropic.Op.ltNot q6 q23 q10) (HB.lt q9) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q23) q51)
                                              have q55 := fun (q22 : ¬Tropic.Promo q6 true q24 q10) => have q49 := (Tropic.Lin.plus q6 q36 true q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5)))
                                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 7))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q45 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q24 _ q47) _ q49 :); (Tropic.Lin.finish q6 q36 true q24 true (Tropic.Pack.spot (Nat.pow 6000000007 3)) (@Tropic.spot_intro q6 _ 3 q24 6000000007 rfl rfl)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 3)) (Tropic.Pack.spot (Nat.pow 6000000007 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))))) 2)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 6)) 1) (Tropic.Pack.swap
                                                                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 7)) (Tropic.Pack.spot (Nat.pow 6000000007 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 6000000007 7))))) q50 1 (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q53 :)
                                              have q57 := fun (q20 : ¬Tropic.Good q6 true false q21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q10 q21 rfl _ _)
                                                (@Tropic.Step.sign_cover q6 q21 q20))
                                              have q58 := Tropic.Step.prod_sign q6 q8 q21 q25 (Tropic.Op.divRow q6 q8 q10) false false q19 (Classical.byContradiction q57)
                                              have q59 := Tropic.spot_intro q6 q36 2 q25 6000000007 rfl rfl
                                              have q60 := Tropic.spot_intro q6 q36 0 q27 6000000007 rfl rfl
                                              have q61 := @Iff.mp _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 q25 q26) (@And.left _ _ (@Slot.nu_bounds _))
                                              have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 2)) (Tropic.Lin.ofGood _ _ _ q26 false _ _ q59 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 0)))
                                                (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q60 q61)
                                              have q63 := Tropic.spot_intro q6 q36 1 q26 6000000007 rfl rfl
                                              have q64 := Tropic.Lin.radd _ _ _ _ q60 _ _ q63 _ _ q59 (Tropic.Op.subRow q6 q25 q26)
                                              have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q64) _ q62
                                              have q67 := Tropic.spot_intro q6 q36 11 q3 6000000007 rfl rfl
                                              have q68 := Tropic.spot_intro q6 q36 9 q31 6000000007 rfl rfl
                                              have q69 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q6 q36 8 _ 6000000007 rfl rfl) _ _ q68 _ _ (@Tropic.Op.scaleMul q6 q35 q31 _ 2 1 (@Tropic.Op.flipMul q6 q31 q35 _
                                                (@Tropic.Op.divRow q6 q31 _)) (@Tropic.Op.scaleInv q6 _ 0 1 (Tropic.Op.castRow q6 2)))
                                              have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzTimes q6 q36 _ (@Tropic.Lin.radd q6 q36 q32 _ (@Tropic.spot_intro q6 q36 10 q32 6000000007 rfl rfl) q3 _ q67 _ _
                                                (@Tropic.spot_intro q6 q36 8 _ 6000000007 rfl rfl) (@Tropic.Op.subRow q6 _ q3)) 2)
                                              have q72 := Tropic.spot_intro q6 q36 10 q32 6000000007 rfl rfl
                                              have q73 := @Iff.mp _ (Tropic.Good q6 true true q32) (@Tropic.Op.leSub q6 _ q3) (@And.left _ _ (@Slot.self_bounds _))
                                              have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 10))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q72 q73) 2
                                              have q79 := Tropic.spot_intro q6 q36 15 q2 6000000007 rfl rfl
                                              have q80 := Tropic.spot_intro q6 q36 12 1000000000 6000000007 rfl rfl
                                              have q81 := Tropic.spot_intro q6 q36 13 (Tropic.Step.one q6) 6000000007 rfl rfl
                                              have q82 := Tropic.Lin.rscale _ _ _ _ q80 _ _ q81 _ _ (Tropic.Op.castRow q6 1000000000)
                                              have q83 := Tropic.spot_intro q6 q36 14 q34 6000000007 rfl rfl
                                              have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ q79 _ _ q80 (Tropic.Op.subRow q6 1000000000 q2)
                                              have q85 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.rscale q6 q36 q35 _ (@Tropic.spot_intro q6 q36 16 q35 6000000007 rfl rfl) _ _ q81 2 1 (@Tropic.Op.scaleInv q6 _ 0 1
                                                (Tropic.Op.castRow q6 2)))) 1000000000
                                              have q86 := Tropic.Lin.rzPlus _ _ _ q82 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q85)
                                              have q87 := @Iff.mp _ (Tropic.Good q6 true true q34) (Tropic.Op.leSub q6 1000000000 q2) (MeshParameters.large (@Rooted.mesh _ qi1))
                                              have q88 := Tropic.spot_intro q6 q36 16 q35 6000000007 rfl rfl
                                              have q90 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                              have q92 := fun (q89 : ¬Tropic.Good q6 true false q35) => Tropic.Op.scalePos _ _ _ _ q90 (Tropic.Step.sign_cover _ _ q89)
                                              have q93 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ q88 (Classical.byContradiction q92)
                                              have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 16)) q93 2000000000
                                              have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 14))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q83 q87) _ q94
                                              have q96 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q86) _ q95
                                              have q98 := fun (q78 : ¬Tropic.Good q6 true false q2) => Tropic.Lin.finish q6 q36 true q2 false (Tropic.Pack.spot (Nat.pow 6000000007 15)) q79 (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 13)) 1000000000)))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 14)) (Tropic.Pack.spot (Nat.pow 6000000007 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 6000000007 12)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 16)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 6000000007 13)) 1)))) 1000000000))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 14))) (Tropic.Pack.times (Tropic.Pack.spot
                                                (Nat.pow 6000000007 16)) 2000000000))) q96 0 (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q78
                                              have q104 := fun (q1 : ¬0 ≤ q4) => have q100 := (fun (q77 : Tropic.Good q6 true false q3) => have q99 := (Tropic.Step.prod_sign q6 q2 q3 q4 rfl false false
                                                (Classical.byContradiction q98) q77 :); (q1 q99 :) :); have q102 := (fun (q66 : Tropic.Good q6 true false q26) => have q71 := (Tropic.Step.prod_sign q6 q7 q26 q31 rfl false false
                                                (Classical.byContradiction q14) q66 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6000000007 9)) (Tropic.Lin.ofGood _ _ _ q3 false _ _ q68 q71) _ q74 :);
                                                have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q70) _ q75 :); (Tropic.Lin.finish q6 q36 true q3 false (Tropic.Pack.spot (Nat.pow 6000000007 11)) q67 (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6000000007 9)) 1)))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 10)) (Tropic.Pack.spot (Nat.pow 6000000007 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 6000000007 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 10))) 2))) q76 1
                                                (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q100 :) :); (Tropic.Lin.finish q6 q36 true q26 false (Tropic.Pack.spot (Nat.pow 6000000007 1)) (@Tropic.spot_intro _ _ 1 _ 6000000007 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6000000007 0)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 6000000007 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 6000000007 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6000000007 0))))) q65 0
                                                                                                             (@Tropic.checked q6 q36 _ 6000000007 rfl rfl) q102 :)
                                              exact Classical.byContradiction q104),
      show 0 ≤ c.s.mu*c.s.nu by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Slot.nu (Quote.s c)
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Slot.I (Quote.s c)
                                 let q6 := HB.b q5
                                 let q7 := HB.a q5
                                 let q8 := Tropic.Op.sub q4 q6 q7
                                 have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q10 := 2 * Slot.a (Quote.s c)
                                 let q11 := Tropic.Op.sub q4 q6 q10
                                 let q12 := Slot.mu (Quote.s c) / Slot.b (Quote.s c)
                                 let q13 := Tropic.Op.sub q4 q12 q2
                                 let q14 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q7) (Tropic.fork q4 2 (fun h => q6) fun h => q10)) (Tropic.fork q4 5
                                   (Tropic.fork q4 4 (fun h => q11) fun h => q13) (Tropic.fork q4 6 (fun h => q2) fun h => q12)) }
                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q7)
                                 have q16 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) 2
                                 have q17 := Tropic.Op.scaleMul q4 2 q7 q10 1 2 rfl (Tropic.Op.castRow q4 2)
                                 have q18 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q14 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q7 17 rfl rfl) _ _ q17
                                 have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q14 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 q10 17 rfl rfl) _ _ (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q10)
                                 have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                 have q21 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q20)
                                 let q24 := Slot.t (Quote.s c)
                                 let q25 := q24 * Slot.ell (Quote.s c)
                                 let q27 := Tropic.Step.zero q4
                                 have q29 := fun (q26 : ¬Tropic.Good q4 true false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24) (Tropic.Op.ltNot q4 q27 q24) (Slot.t_pos (Quote.s c)) (Tropic.Step.sign_cover _ _ q26)
                                 let q31 := HB.ell q5
                                 have q33 := fun (q30 : ¬Tropic.Good q4 true false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q4 true true q31) (Tropic.Op.ltNot q4 q27 q31) (HB.ell_pos q5) (Tropic.Step.sign_cover _ _ q30)
                                 have q34 := Tropic.Step.prod_sign q4 q24 q31 q25 rfl false false (Classical.byContradiction q29) (Classical.byContradiction q33)
                                 have q37 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 q12 q2) (@And.left _ _ (@Slot.nu_bounds _))
                                 have q38 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q37
                                 have q49 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 q6 q10) (Params.b_le (Quote.s c))
                                 have q50 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q4 q14 4 q11 17 rfl rfl) q49
                                 have q54 := fun (q52 : Tropic.Good q4 true true q8) => Iff.mp (Tropic.Op.ltNot q4 q7 q6) (HB.lt q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q7) q52)
                                 have q56 := fun (q1 : ¬0 ≤ Slot.mu (Quote.s c) * q2) => have q43 := (fun (q41 : Tropic.Good q4 true false q2) => have q42 := (Tropic.Step.prod_sign q4 q25 q2 (Slot.mu
                                   (Quote.s c) * q2) rfl false false q34 q41 :); (q1 q42 :) :); have q45 := (fun (q23 : Tropic.Good q4 true false q6) => have q35 := (Tropic.Step.prod_sign q4 q25 (Tropic.Op.inv q4 q6) q12
                                   (Tropic.Op.divRow q4 q25 q6) false false q34 (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 q6 _ rfl _ _) q23) :); have q36 := (Tropic.Lin.ofGood _ _ _ q2 false _ _
                                   (Tropic.spot_intro q4 q14 7 q12 17 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 7)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q38 :);
                                   have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ q2 _ (@Tropic.Lin.radd q4 q14 q13 _ (@Tropic.spot_intro q4 q14 5 q13 17 rfl rfl) q2 _ (Tropic.spot_intro q4 q14 6 q2 17 rfl rfl) q12 _
                                   (@Tropic.spot_intro q4 q14 7 q12 17 rfl rfl) (@Tropic.Op.subRow q4 q12 q2))) _ q39 :); (Tropic.Lin.finish q4 q14 true q2 false (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q4 q14 6 q2 17 rfl rfl)
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q40 0 (@Tropic.checked q4 q14 _ 17 rfl rfl) q43 :) :); have q47 := (fun (q22 : Tropic.Promo q4 true q8 q6) =>
                                   Tropic.Step.promo_sign _ _ _ _ q22 (Tropic.Step.sign_cover _ _ q45) :); have q48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q14 2 q6 17 rfl rfl) q47 :);
                                   have q51 := (Tropic.Lin.plus q4 q14 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q50 :);
                                   (Tropic.Lin.finish q4 q14 true q8 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                      (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q51) 1 (@Tropic.checked q4 q14 _ 17 rfl rfl) q54 :)
                                 exact Classical.byContradiction q56)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 := Params.limit q2 c
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q4
   let q10 := Quote.floor c
   let q11 := Tropic.Step.one q8
   let q13 := Scale.res q4 q10
   let q14 := q10 - Scale.R.val q13
   have q15 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q16 := q3.bar
   have q17 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q18 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q16 q11 (And.left q15) (Tropic.Step.cmp_z _ _ _ _ q17)
   have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
   have q20 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 12) (Ej 17) q11) (@Iff.refl _) q19
   let q21 := Ej 0
   have q22 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) q9) (Slack 600000000)) (Slack 580000000)) q21)
   have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
   have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
   let q25 := max (Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c) 0
   let q26 := Scale.v (EjS 17)
   let q27 := Tropic.Step.cost q8 q26
   let q28 := Scale.R.val (v / amount b) - q5
   let q29 := max q28 0
   let q30 := Tropic.Step.zero q8
   let q31 := Tropic.Op.sub q8 q29 q30
   let q32 := Slack 0
   let q33 := Scale.R.val (amount b)
   let q34 := Scale.R.val (gain b c f)
   let q35 := q34 / q33
   let q36 := Scale.R.val (Plates.incrementN z c f A)
   let q37 := q36 / q33
   let q38 := Scale.R.val (gain b c f / amount b + q13) + Scale.R.val (Plates.incrementN z c f A / amount b)
   have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
   let q40 := Tropic.Op.inv q8 q33
   let q41 := Q 510000000
   let q42 : (Tropic.Basis q8) := { base := 43, env := Tropic.fork q8 21 (Tropic.fork q8 10 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q10) (Tropic.fork q8 2 (fun h => q25) (Tropic.fork q8 3 (fun h =>
                                      Tropic.Op.sub q8 q9 q26) fun h => q26))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q9) (Tropic.fork q8 6 (fun h => q27) fun h => Tropic.Step.cost q8 q9)) (Tropic.fork q8 8 (fun h => Ej 17)
                                      (Tropic.fork q8 9 (fun h => q14) fun h => q29)))) (Tropic.fork q8 15 (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => q31) fun h => Slack 580000000) (Tropic.fork q8 13 (fun h => Tropic.Step.cost q8
                                      (Slack 580000000)) (Tropic.fork q8 14 (fun h => q32) fun h => Tropic.Step.cost q8 q21))) (Tropic.fork q8 18 (Tropic.fork q8 16 (fun h => q21) (Tropic.fork q8 17 (fun h => Ej 12) fun h =>
                                      Tropic.Step.cost q8 (Ej 12))) (Tropic.fork q8 19 (fun h => q28) (Tropic.fork q8 20 (fun h => q5) fun h => Scale.R.val v / q33))))) (Tropic.fork q8 32 (Tropic.fork q8 26 (Tropic.fork q8 23
     (Tropic.fork q8 22 (fun h => Tropic.Op.sub q8 q29 q28) fun h => q30) (Tropic.fork q8 24 (fun h => Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c) (Tropic.fork q8 25 (fun h => 50 * Params.target q2 c) fun h => q35)))
     (Tropic.fork q8 29 (Tropic.fork q8 27 (fun h => Tropic.Op.sub q8 q25 (Scale.R.val (gain b c f / amount b) - 50 * Params.target q2 c)) (Tropic.fork q8 28 (fun h => Scale.R.val q13) fun h => Scale.R.val
     (gain b c f / amount b) + Scale.R.val q13)) (Tropic.fork q8 30 (fun h => q37) (Tropic.fork q8 31 (fun h => q38) fun h => Tropic.Op.sub q8 (Scale.R.val v / q33) q38)))) (Tropic.fork q8 37 (Tropic.fork q8 34 (Tropic.fork q8 33 (fun h =>
     q10 + 50 * Params.target q2 c) fun h => Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5) (Tropic.fork q8 35 (fun h => q36 - 0) (Tropic.fork q8 36 (fun h => q36) fun h => Tropic.Op.sub q8 (max (q36 - 0) 0) (q36 - 0))))
     (Tropic.fork q8 40 (Tropic.fork q8 38 (fun h => max (q36 - 0) 0) (Tropic.fork q8 39 (fun h => q33) fun h => q40)) (Tropic.fork q8 41 (fun h => Tropic.Op.sub q8 q32 q41) (Tropic.fork q8 42 (fun h => q41) fun h =>
     Tropic.Op.sub q8 q21 q41))))) }
   have q43 := Tropic.spot_intro q8 q42 7 (Tropic.Step.cost q8 q9) 43 rfl rfl
   have q44 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) q9 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q15))
   let q45 := Tropic.Step.two q8
   have q46 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) q9) (Slack 600000000)) (Slack 580000000)) q21)
   have q47 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q44) q46
   have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q43 q24) _ q47
   have q52 := fun (q50 : Tropic.Good q8 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q50)
   have q60 := Tropic.spot_intro q8 q42 3 (Tropic.Op.sub q8 q9 q26) 43 rfl rfl
   have q61 := @congrArg _ (NSA.Obj.El (fixed ℝ)) _ _ Scale.v (@Rooted.mid _ qi1)
   have q62 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q9 q26)) (Tropic.Op.eqSub q8 q9 q26) q61
   have q66 := fun (q58 : ¬Tropic.Cmp q8 q45 q9 q26) => have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) q58 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 4))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Lin.ofGood _ _ false q9 true _ _ q60 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q42 _ q9 _ (@Tropic.Lin.radd q8 q42 _ _
     (@Tropic.spot_intro q8 q42 3 _ 43 rfl rfl) q26 _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) q9 _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) (@Tropic.Op.subRow q8 q9 q26))) _ q63 :);
     (Tropic.Lin.finish q8 q42 false q9 true (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
        (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) q64 0
        (@Tropic.checked q8 q42 _ 43 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q44) :)
   have q67 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q44)
   have q68 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 6 q27 43 rfl rfl) (Tropic.Step.cost_lb q8 q26) q67 (Tropic.Mag.twoMark q8 (Scale.v q3.h))
   have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q8 q42 _ q45 q9 _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) q26 _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) (Classical.byContradiction q66) (Tropic.Step.cmp_z _ _ _ _ q44)
     (Tropic.Mag.twoMark q8 (Scale.v q3.h)))
   have q71 := fun (q49 : Tropic.Cmp q8 q45 q27 q11) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 6 q27 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) q49 q52 (Tropic.Mag.twoMark q8 (Scale.v q3.h)) :);
     have q54 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ (@Tropic.Mag.negUnit q8 q42 _ (@Tropic.Mag.ofOne q8 q42 _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl)))) _ q53 :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q8 q42 6 q27 43 rfl rfl) _ q54 (@Tropic.checked q8 q42 _ 43 rfl rfl) :); have q56 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q8 q42 6 q27 43 rfl rfl) q55 :); have q57 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q8 q42 _ _ (@Tropic.Mag.ofOne q8 q42 _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl))) _ q56 :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) q44 q18 _ (Tropic.Mag.plus _ _ _ _ q57 _ q69) (@Tropic.checked q8 q42 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :)
   have q72 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 6 q27 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) (Tropic.Step.cost_ub _ _ q71) q52 q46
   have q78 := fun (q73 : ¬Tropic.Cmp q8 q45 q26 q9) => have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 5)) q74
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Lin.ofGood _ _ false q26 true _ _ q60 q62) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q42 _ q26 _ (@Tropic.Lin.radd q8 q42 _ _ q60 q26 _
     (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) q9 _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) (@Tropic.Op.subRow q8 q9 q26))) _ q75 :);
     (Tropic.Lin.finish q8 q42 false q26 false (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
        (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))))) q76 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q67 :)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 4 q26 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 5 q9 43 rfl rfl) (Classical.byContradiction q78) q67 q46
   have q80 := Tropic.Mag.plus _ _ _ _ q48 _ (Tropic.Mag.plus _ _ _ _ q72 _ q79)
   have q81 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 6 _ 43 rfl rfl) _ q80 (@Tropic.checked q8 q42 _ 43 rfl rfl)
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 8 (Ej 17) 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (And.right (EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q20) q81
   have q83 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 8))))) 43 rfl rfl
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 8 (Ej 17) 43 rfl rfl) q20 q18 _ q82 q83
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q28 _ (@Tropic.spot_intro q8 q42 19 q28 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 20 q5 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q42 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 22 _ 43 rfl rfl) q28 _ (@Tropic.spot_intro q8 q42 19 q28 43 rfl rfl) q29 _
     (@Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q28))
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 25 _ 43 rfl rfl) q35 _ (@Tropic.spot_intro q8 q42 26 q35 43 rfl rfl)
     (@Tropic.Op.subRow q8 q35 _)) _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 27 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 24 _ 43 rfl rfl) q25 _ (@Tropic.spot_intro q8 q42 2 q25 43 rfl rfl)
     (@Tropic.Op.subRow q8 q25 _)))
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q30 _ (@Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q29 _
     (@Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30))) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q42 q35 _ (@Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 28 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 29 _ 43 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 29 _ 43 rfl rfl) q37 _ (@Tropic.spot_intro q8 q42 30 q37 43 rfl rfl) q38 _ (@Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) rfl) _
     (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 32 _ 43 rfl rfl) q38 _ (@Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q38)))
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 34 _ 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 20 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 33 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5)) _
     (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q14 _ (Tropic.spot_intro q8 q42 9 q14 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 28 _ 43 rfl rfl) q10 _ (@Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) (@Tropic.Op.subRow q8 q10 _)))
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q10 _ (@Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 25 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q42 33 _ 43 rfl rfl) rfl)) _ q90
   have q92 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q88) _ (Tropic.Lin.rzPlus _ _ _ q89 _ q91)
   have q93 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q30)
   have q94 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q93
   have q95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q92) (Tropic.Pack.spot (Nat.pow 43 23)) q94
   have q98 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30)))
   have q99 := Tropic.Lin.ofGood _ _ false q29 false _ _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) rfl
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 35 _ 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q36 _ (Tropic.spot_intro q8 q42 36 q36 43 rfl rfl)
     (@Tropic.Op.subRow q8 q36 q30)) _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 37 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 35 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 38 _ 43 rfl rfl)
     (@Tropic.Op.subRow q8 _ _)))
   have q123 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q30)
   have q124 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q123
   have q125 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q122) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23))) q124
   have q127 := Tropic.Lin.ofGood _ _ true q36 false _ _ (@Tropic.spot_intro q8 q42 37 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q30)
   have q132 := fun (q130 : ¬Tropic.Good q8 true false q40) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos)
     (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q33 q40 rfl _ _) (@Tropic.Step.sign_cover q8 q40 q130))
   have q146 := fun (q142 : Tropic.Good q8 false false q33) => have q143 := (Iff.mpr (Tropic.Step.inv_good q8 q33 q40 rfl false false) q142 :); have q144 := (Iff.mp (Tropic.Step.inv_good q8 q33 q40 rfl true true)
     (Tropic.Step.of_zero _ _ true q143) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos) q144 :)
   have q147 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q42 39 q33 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 40 q40 43 rfl rfl) rfl q146
   let q148 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Ej 12) (Slack 600000000)) (Slack 580000000)) q21
   have q149 := Tropic.Mag.ofUnit _ _ q148 _ (Tropic.Mag.negUnit _ _ _ q147)
   have q150 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ (@Tropic.Mag.ofOne q8 q42 _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl))) _ q149
   have q151 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q148 _ _ (@Tropic.Mag.leftMark q8 q148 _ q21 (@Tropic.Mag.rootMark q8 q148)))
   have q153 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q148 _ _ (@Tropic.Mag.leftMark q8 q148 _ q21 (@Tropic.Mag.rootMark q8 q148)))
   have q154 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 39 q33 43 rfl rfl) big q18 q153
   have q159 := Tropic.spot_intro q8 q42 12 (Slack 580000000) 43 rfl rfl
   have q160 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl)
   have q161 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q42 13 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 q148 _ _ (@Tropic.Mag.leftMark q8 q148 _ q21 (@Tropic.Mag.rootMark q8 q148)))
   have q162 := @Nat.le_of_ble_eq_true (Nat.succ 580000000) 600000000 rfl
   have q163 := @Iff.mp _ (¬Tropic.Cmp q8 (Slack 600000000) (Slack 580000000) q11) (@Iff.refl _) (Slack_gap q162)
   have q164 := Tropic.Mag.weak _ _ _ q45 _ _ q159 _ _ (@Tropic.spot_intro q8 q42 13 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 (Slack 580000000)) (Tropic.Step.cmp_z _ _ _ _ q163) (Tropic.Mag.twoMark q8 q148)
   have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q148 _ q160) _ (Tropic.Mag.plus _ _ _ _ q161 _ q164)
   have q166 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))))) 43 rfl rfl
   have q167 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ q159 q163 q18 _ q165 q166
   have q168 := Tropic.spot_intro q8 q42 15 (Tropic.Step.cost q8 q21) 43 rfl rfl
   have q169 := Tropic.Mag.marked _ _ _ _ _ q168 (@Tropic.Mag.rightMark q8 q148 _ q21 (@Tropic.Mag.rootMark q8 q148))
   have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q148 _ q160) _ q169
   have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 41 _ 43 rfl rfl) q41 _ (@Tropic.spot_intro q8 q42 42 q41 43 rfl rfl) q32 _ (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl)
     (@Tropic.Op.subRow q8 q32 q41)) _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 43 _ 43 rfl rfl) q41 _ (@Tropic.spot_intro q8 q42 42 q41 43 rfl rfl) q21 _
     (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) (@Tropic.Op.subRow q8 q21 q41)))
   have q173 := And.right (And.right (And.right (Slack_growth 0)))
   have q174 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q32 q41)) (Tropic.Op.eqSub q8 q32 q41) q173
   have q175 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q42 41 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ true q174)
   have q176 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q172) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 41))) q175
   have q178 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q21 q41)) (Tropic.Op.eqSub q8 q21 q41) (And.left (And.right (Ej_trigger 17)))
   have q179 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q42 43 _ 43 rfl rfl) (Tropic.Step.of_zero _ _ false q178)
   have q182 := fun (q171 : ¬Tropic.Promo q8 true q32 q21) => have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) q171 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 16))) q177 (Tropic.Pack.spot (Nat.pow 43 43)) q179 :); (Tropic.Lin.finish q8 q42 true q32 true (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 41)) (Tropic.Pack.spot (Nat.pow 43 42))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 43 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 43)) (Tropic.Pack.spot (Nat.pow 43 42))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 43 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 41)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))
                                                                           (Tropic.Pack.spot (Nat.pow 43 43)))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q180) 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q30 q32)
     (@And.left _ _ (Slack_growth 0))) :)
   have q183 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182)
   have q184 := @Nat.le_of_ble_eq_true (Nat.succ 0) 580000000 rfl
   have q185 := @Iff.mp _ (¬Tropic.Cmp q8 (Slack 580000000) q32 q11) (@Iff.refl _) (Slack_gap q184)
   have q186 := Tropic.Step.cmp_link _ q45 _ _ q183 (Tropic.Step.cmp_z _ _ _ _ q185)
   have q187 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) _ _ q168 (Tropic.Step.cost_lb q8 q21) q186 (Tropic.Mag.twoMark q8 q148)
   have q188 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) q183 (Tropic.Step.cmp_z _ _ _ _ q185) (Tropic.Mag.twoMark q8 q148)
   have q189 := Tropic.Mag.plus _ _ _ _ q170 _ (Tropic.Mag.plus _ _ _ _ q187 _ q188)
   have q190 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14))))))) 43 rfl rfl
   have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl) q185 q18 _ q189 q190
   have q193 := Tropic.spot_intro q8 q42 18 (Tropic.Step.cost q8 (Ej 12)) 43 rfl rfl
   have q194 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
   have q195 := @Iff.mp _ (¬Tropic.Cmp q8 q21 (Ej 12) q11) (@Iff.refl _) q194
   have q196 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 17 (Ej 12) 43 rfl rfl) _ _ q193 (Tropic.Step.cost_lb q8 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q195) (Tropic.Mag.twoMark q8 q148)
   have q197 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q193 q153) _ q196
   have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q148 _ q160) _ q197
   have q199 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 17))))))) 43 rfl rfl
   have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 17 (Ej 12) 43 rfl rfl) q195 q18 _ q198 q199
   have q204 := Tropic.Lin.ofGood _ _ true q31 false _ _ (@Tropic.spot_intro q8 q42 27 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q30)
   have q206 := Tropic.spot_intro q8 q42 32 (Tropic.Op.sub q8 (Scale.R.val v / q33) q38) 43 rfl rfl
   have q207 := @Iff.mp (Scale.R.val (v / amount b) ≤ Scale.R.val (gain b c f / amount b + q13 + Plates.incrementN z c f A / amount b)) (Tropic.Good q8 true true (Tropic.Op.sub q8 (Scale.R.val v / q33) q38)) (Tropic.Op.leSub q8
     (Scale.R.val v / q33) q38) (@Iff.mp _ _ (@RTrop.le q4 _ _) u)
   have q209 := Tropic.spot_intro q8 q42 34 (Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5) 43 rfl rfl
   have q210 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q10 + 50 * Params.target q2 c) q5)) (@Tropic.Op.leSub q8 _ q5) fit
   have q222 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ q160) _ (@Tropic.Mag.plus q8 q42 _ _ (@Tropic.Mag.marked q8 q42 _ _ _ (@Tropic.spot_intro q8 q42 13 _ 43 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q22))) _ (@Tropic.Mag.weak q8 q42 _ q45 _ _ q159 _ _ (@Tropic.spot_intro q8 q42 13 _ 43 rfl rfl) (Tropic.Step.cost_lb q8 (Slack 580000000)) (Tropic.Step.cmp_z _ _ _ _ q163) q46))
   have q223 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ q159 q163 q18 _ q222 q166
   have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q42 _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ q160) _ (@Tropic.Mag.marked q8 q42 _ q21 _ q168 (@Tropic.Mag.rightMark q8 _ _ q21 q22))) _ (@Tropic.Mag.plus q8 q42 _ _
     (@Tropic.Mag.weak q8 q42 _ q45 q21 _ (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) _ _ q168 (Tropic.Step.cost_lb q8 q21) q186 q46) _ (@Tropic.Mag.weak q8 q42 _ q45 q32 _ (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl) q21 _
     (Tropic.spot_intro q8 q42 16 q21 43 rfl rfl) q183 (Tropic.Step.cmp_z _ _ _ _ q185) q46))
   have q226 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 14 q32 43 rfl rfl) q185 q18 _ q225 q190
   have q227 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 _ _ q160) _ (@Tropic.Mag.plus q8 q42 _ _ (@Tropic.Mag.marked q8 q42 _ _ _ q193 (@Tropic.Mag.leftMark q8 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q23))) _
     (@Tropic.Mag.weak q8 q42 _ q45 _ _ (Tropic.spot_intro q8 q42 17 (Ej 12) 43 rfl rfl) _ _ q193 (Tropic.Step.cost_lb q8 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q195) q46))
   have q228 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 17 (Ej 12) 43 rfl rfl) q195 q18 _ q227 q199
   have q234 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q28 _ (@Tropic.spot_intro q8 q42 19 q28 43 rfl rfl) q5 _ (@Tropic.spot_intro q8 q42 20 q5 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q42 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))) _ (@Tropic.Lin.rzPlus q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 22 _ 43 rfl rfl) q28 _ (@Tropic.spot_intro q8 q42 19 q28 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q28)) _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 25 _ 43 rfl rfl) q35 _
     (@Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) (@Tropic.Op.subRow q8 q35 _)))
   have q235 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 27 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 24 _ 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl)
     (@Tropic.Op.subRow q8 q25 _))) _ (@Tropic.Lin.radd q8 q42 _ _ q206 q38 _ (@Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 21 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q38))
   have q236 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q10 _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 25 _ 43 rfl rfl) _ _
     (@Tropic.spot_intro q8 q42 33 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.radd q8 q42 _ _ q209 q5 _ (@Tropic.spot_intro q8 q42 20 q5 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 33 _ 43 rfl rfl) (@Tropic.Op.subRow q8 _ q5))
   have q237 := Tropic.Lin.rzPlus _ _ _ q234 _ (Tropic.Lin.rzPlus _ _ _ q235 _ q236)
   have q240 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30)))
   have q241 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q93
   have q242 := Tropic.Lin.ofGood _ _ true q29 false _ _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Tropic.Op.maxY q8 q28 q30)
   have q243 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q241 (Tropic.Pack.spot (Nat.pow 43 11)) q242
   have q245 := fun (q239 : ¬Tropic.Good q8 true false q29) => Tropic.Lin.finish q8 q42 true q29 false (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 11))))
     (Tropic.Lin.plus _ _ _ _ _ q240 _ q243) 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q239
   have q247 := fun (q238 : Tropic.Promo q8 false q10 q29) => Tropic.Step.promo_sign _ _ _ _ q238 (Classical.byContradiction q245)
   have q248 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) q247
   have q249 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q237) (Tropic.Pack.spot (Nat.pow 43 10)) q248
   have q256 := Tropic.checked q8 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))))) 43 rfl rfl
   have q268 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q42 27 _ 43 rfl rfl) (@Tropic.Op.maxX q8 _ q30)
   have q271 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (@Tropic.Lin.ofGood q8 q42 _ q10 _ _ _ q206 q207) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34)))
     (@Tropic.Lin.ofGood q8 q42 _ q10 _ _ _ q209 q210)
   have q281 := @Scale.R.mod q4 (gain b c f / amount b + q13 + Plates.incrementN z c f A / amount b)
   have q294 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q42 _ (@Tropic.Lin.radd q8 q42 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q30 _ (Tropic.spot_intro q8 q42 23 q30 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (@Tropic.Op.subRow q8 q29 q30))) _ (@Tropic.Lin.radd q8 q42 _ _ (@Tropic.spot_intro q8 q42 24 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 25 _ 43 rfl rfl) q35 _
     (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) (@Tropic.Op.subRow q8 q35 _))
   have q295 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q86 _ q294) _ (Tropic.Lin.rzPlus _ _ _ q235 _ q236)
   have q296 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q295) (Tropic.Pack.spot (Nat.pow 43 23)) q94
   have q301 := fun (q299 : Tropic.Good q8 false false q40) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q33) (¬Tropic.Good q8 true true q33) (Tropic.Op.ltNot q8 q30 q33) (Iff.mp (@RTrop.lt q4 0 (amount b)) pos)
     (@Iff.mp _ _ (Tropic.Step.inv_good q8 q33 q40 rfl true true) (@Tropic.Step.of_zero q8 q40 _ q299))
   have q312 := Tropic.Lin.ofGood _ _ true q31 false _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) (And.left (MeshLaw.floor m hc))
   have q313 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 1)) q312 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q209 q210)
   have q314 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q206 q207) _ q313
   have q333 := fun (q1 : ¬AlmostLE (Slack 600000000) (Scale.R.val (v / amount b)) q5) => have q103 := (fun (q102 : ¬Tropic.Cmp q8 (Slack 600000000) q11 q29) => q1 (@Iff.mpr _ _ (@Iff.refl _) q102) :);
     have q104 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) q18 :); have q106 := (fun (q97 : ¬Tropic.Cmp q8 q45 q29 q31) => have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q97 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 23)) q99 (Tropic.Pack.spot (Nat.pow 43 11)) q100 :); (Tropic.Lin.finish q8 q42 false q29 false (Tropic.Pack.spot
     (Nat.pow 43 10)) (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 23)) (Tropic.Pack.spot (Nat.pow 43 11)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q104 :) :);
     have q108 := (fun (q96 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q29 q28)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q104 (Tropic.Op.maxComp q8 q28 q30 q96) :); have q109 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q108) :); have q110 := (Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q8 q42 22 _ 43 rfl rfl) q109 :); have q112 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q104 :);
     have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (Classical.byContradiction q103) q18 (Tropic.Mag.rootMark q8 (Slack 600000000)) :);
     have q117 := (fun (q111 : Tropic.Promo q8 true q31 q25) => have q113 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) q112 :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q8 q42 _ _
     (@Tropic.Mag.weak q8 q42 _ q45 q29 _ (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Classical.byContradiction q106) q104 (@Tropic.Mag.twoMark q8 _)) _
     (@Tropic.Mag.weak q8 q42 _ q45 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q25 _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) q112 (@Tropic.Mag.twoMark q8 _))) :);
     have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q113 _ q115 (@Tropic.checked q8 q42 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q110
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q118 :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl)
     (Classical.byContradiction q103) q18 q151 :); have q155 := (Tropic.Mag.plus _ _ _ _ q150 _ (Tropic.Mag.plus _ _ _ _ q152 _ q154) :); have q202 := (fun (q120 : Tropic.Promo q8 true q31 q37) => have q134 := (fun
     (q129 : Tropic.Good q8 true true q36) => have q133 := (Tropic.Step.prod_sign q8 q36 q40 q37 (Tropic.Op.divRow q8 q36 q33) true false q129 (Classical.byContradiction q132) :); (Tropic.Step.promo_sign _ _ _ _ q120 q133 :) :);
     have q136 := (fun (q121 : ¬Tropic.Promo q8 true q36 (max (q36 - 0) 0)) => have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q42 38 _ 43 rfl rfl) q121 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 38))) q126 (Tropic.Pack.spot (Nat.pow 43 37)) q127 :); (Tropic.Lin.finish q8 q42 true q36 true (Tropic.Pack.spot (Nat.pow 43 36)) (Tropic.spot_intro q8 q42 36 q36 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 35)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 36)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 37)) (Tropic.Pack.spot (Nat.pow 43 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 23)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 38))) (Tropic.Pack.spot (Nat.pow 43 37)))) (Tropic.Lin.plus _ _ _ _ _ q125 _ q128) 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q134 :) :); have q137 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q136) :); have q141 := (fun (q138 : Tropic.Good q8 false false q36) => have q139 := (Tropic.Step.prod_left q8 q36 q40 q37 (Tropic.Op.divRow q8 q36 q33) q138 :); (Tropic.Step.cmp_link _ q45 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q120) q112 q139 :) :); have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q42 q148 _ (@Tropic.Mag.ofMul q8 q42 q36 _ (Tropic.spot_intro q8 q42 36 q36 43 rfl rfl) q40 _
     (Tropic.spot_intro q8 q42 40 q40 43 rfl rfl) q37 _ (Tropic.spot_intro q8 q42 30 q37 43 rfl rfl) (Tropic.Op.divRow q8 q36 q33) (@Tropic.Step.cmp_link q8 q45 q31 q37 (Tropic.Step.promo_cmp _ _ _ _ q120) q112))) _
     (@Tropic.Mag.weak q8 q42 q148 q45 q36 _ (Tropic.spot_intro q8 q42 36 q36 43 rfl rfl) _ _ (@Tropic.spot_intro q8 q42 38 _ 43 rfl rfl) q137 q141 (@Tropic.Mag.twoMark q8 q148)) :); have q157 := (Tropic.Mag.plus _ _ _ _ q156 _
     (@Tropic.Mag.plus q8 q42 q148 _ (@Tropic.Mag.weak q8 q42 q148 q45 q29 _ (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Classical.byContradiction q106) q104
     (@Tropic.Mag.twoMark q8 q148)) _ (@Tropic.Mag.weak q8 q42 q148 q45 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q37 _ (Tropic.spot_intro q8 q42 30 q37 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q120) q112
     (@Tropic.Mag.twoMark q8 q148))) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q42 38 _ 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Plates.incrementN_sat n z qi1 qi2 c f (@And.left _ _ hc) y sat A a)) (Tropic.Step.cmp_link _ q45 _ _ q137 q141) _ (Tropic.Mag.plus _ _ _ _ q155 _ q157) (@Tropic.checked q8 q42 _ 43 rfl rfl) :);
     have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q167) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q200) :) :); have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 30 q37 43 rfl rfl) q202 :); have q205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 27)) q204 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30))) q203 :); have q217 := (fun
     (q214 : Tropic.Good q8 true true q31) => have q215 := (Tropic.Step.sign_zero _ q31 (Tropic.Op.maxY q8 q28 q30) q214 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q104 q215 :) :); have q219 := (fun
     (q85 : ¬Tropic.Promo q8 false q31 q14) => have q208 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 9 q14 43 rfl rfl) q85 :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34)))
     (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q209 q210) (Tropic.Pack.spot (Nat.pow 43 9)) q208 :); have q212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32)))
     (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q206 q207) _ q211 :); have q213 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q95 _ q119) _ (Tropic.Lin.plus _ _ _ _ _ q205 _ q212) :); (Tropic.Lin.finish q8 q42 true q31 true
     (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot
     (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 29))
     (Tropic.Pack.spot (Nat.pow 43 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))))))) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 30)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))) (Tropic.Pack.spot (Nat.pow 43 9)))))) q213 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q217 :) :);
     have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :); have q230 := (fun (q12 : ¬Tropic.Cmp q8 q9 q11 q14) => have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 9 q14 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) q12 (Tropic.Step.cmp_link _ q45 _ _ q220 q112) _ (@Tropic.Mag.plus q8 q42 _ _ (@Tropic.Mag.weak q8 q42 _ _ q11 _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) (Classical.byContradiction q103) q18 (@Tropic.Mag.rightMark q8 _ _ _ q23)) _ (@Tropic.Mag.plus q8 q42 _ _ (@Tropic.Mag.weak q8 q42 _ q45 q29 _
     (Tropic.spot_intro q8 q42 10 q29 43 rfl rfl) q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Classical.byContradiction q106) q104 q46) _ (@Tropic.Mag.weak q8 q42 _ q45 q31 _ (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) q14 _
     (Tropic.spot_intro q8 q42 9 q14 43 rfl rfl) q220 q112 q46))) (@Tropic.checked q8 q42 _ 43 rfl rfl) :); have q224 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q221) q223 :); have q229 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q224 q226) q228 :); (Tropic.Mag.finish _ _ q229 :) :); have q232 := (fun (q6 : Tropic.Cmp q8 q9 q10 q11) => @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q4 q10) q6) (Classical.byContradiction q230) :); have q266 := (fun (q261 : Tropic.Promo q8 true q10 q25) => have q262 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q261)
     (Tropic.Step.cmp_z _ _ _ _ q232) :); have q263 := (Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q262 :);
     have q264 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q261) (Tropic.Step.cmp_z _ _ _ _ q232)
     (Tropic.Mag.twoMark q8 q9) :); have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) q232 q18 _ (Tropic.Mag.plus _ _ _ _ q263 _ q264)
     (@Tropic.checked q8 q42 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :) :); have q267 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) q266 :); have q269 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 2))) q267 (Tropic.Pack.spot (Nat.pow 43 27)) q268 :); have q276 := (fun (q274 : Tropic.Good q8 true true q10) => have q275 := (Tropic.Step.sign_zero q8 q10 (And.left (MeshLaw.floor m hc)) q274 :);
     (Tropic.Step.cmp_z _ _ _ _ q232 q275 :) :); have q285 := (fun (q251 : ¬Tropic.Good q8 false false q35) => have q254 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) _ _
     (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (@Scale.R.mod q4 (gain b c f / amount b)) q251 (Tropic.Mag.rootMark q8 q9) :); have q258 := (fun (q253 : Tropic.Cmp q8 q45 q10 q35) => have q255 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) q253 (Tropic.Step.cmp_z _ _ _ _ q232) (Tropic.Mag.twoMark q8 q9) :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) q232 q18 _ (Tropic.Mag.plus _ _ _ _ q254 _ q255) q256 :); (Tropic.Mag.finish _ _ q257 :) :);
     have q259 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) q258 :); have q260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))
     (@Tropic.Lin.ofGood q8 q42 _ q10 _ _ _ (@Tropic.spot_intro q8 q42 22 _ 43 rfl rfl) q109) (Tropic.Pack.spot (Nat.pow 43 26)) q259 :); have q278 := (fun (q252 : ¬Tropic.Promo q8 true q10 q38) =>
     have q270 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) q252 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q270 _ q271 :);
     have q273 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q249 _ q260) _ (Tropic.Lin.plus _ _ _ _ _ q269 _ q272) :); (Tropic.Lin.finish q8 q42 true q10 true (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19))
     (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1))
     (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 34))))))) q273 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q276 :) :); have q279 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q278) :); have q280 := (Tropic.Step.cmp_link _ q45 _ _ q279
     (Tropic.Step.cmp_z _ _ _ _ q232) :); have q282 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) q281 q280 (Tropic.Mag.rootMark q8 q9) :);
     have q283 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) q279 (Tropic.Step.cmp_z _ _ _ _ q232) (Tropic.Mag.twoMark q8 q9) :);
     have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) q232 q18 _ (Tropic.Mag.plus _ _ _ _ q282 _ q283) (@Tropic.checked q8 q42 _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ q284 :) :); have q287 := (fun (q250 : Tropic.Cmp q8 q45 q10 q35) => Tropic.Step.cmp_link _ _ _ _ q250 (Tropic.Step.cmp_z _ _ _ _ q232) (Classical.byContradiction q285) :);
     have q288 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) q287 :); have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22)))
     (@Tropic.Lin.ofGood q8 q42 _ q10 _ _ _ (@Tropic.spot_intro q8 q42 22 _ 43 rfl rfl) q109) (Tropic.Pack.spot (Nat.pow 43 26)) q288 :); have q303 := (fun (q298 : ¬Tropic.Good q8 false false q34) => Tropic.Step.prod_nz q8 q34 q40 q35
     (Tropic.Op.divRow q8 q34 q33) q298 q301 (Classical.byContradiction q285) :); have q304 := (Tropic.Step.of_zero q8 q34 false (Classical.byContradiction q303) :); have q305 := (Tropic.Step.prod_sign q8 q34 q40 q35
     (Tropic.Op.divRow q8 q34 q33) false false q304 (Classical.byContradiction q132) :); have q306 := (fun (q297 : Tropic.Promo q8 false q31 q35) => Tropic.Step.promo_sign _ _ _ _ q297 q305 :);
     have q307 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 26 q35 43 rfl rfl) q306 :); have q308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 26)) q307 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 2))) q118 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) q110 _ q308 :); have q317 := (fun (q293 : ¬Tropic.Promo q8 true q31 q38) =>
     have q310 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) q293 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 27)) q204 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 31))) q310 :); have q315 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q296 _ q309) _ (Tropic.Lin.plus _ _ _ _ _ q311 _ q314) :); (Tropic.Lin.finish q8 q42 true q31 true (Tropic.Pack.spot (Nat.pow 43 11))
     (Tropic.spot_intro q8 q42 11 q31 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot
     (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 26)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))))) q315 0 (@Tropic.checked q8 q42 _ 43 rfl rfl) q217 :) :); have q318 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q317) :);
     have q319 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) q281 (Tropic.Step.cmp_link _ q45 _ _ q318 q112) (Tropic.Mag.rootMark q8 q9) :); have q322 := (fun
     (q292 : Tropic.Promo q8 true q10 q38) => have q320 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q292)
     (Tropic.Step.cmp_z _ _ _ _ q232) (Tropic.Mag.twoMark q8 q9) :); have q321 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) q232 q18 _
     (Tropic.Mag.plus _ _ _ _ q319 _ q320) (@Tropic.checked q8 q42 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q321 :) :); have q323 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q42 31 q38 43 rfl rfl) q322 :);
     have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) q323 _ q271 :); have q327 := (fun (q233 : ¬Tropic.Promo q8 true q10 q25) => have q290 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) q233 :); have q291 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q290 (Tropic.Pack.spot (Nat.pow 43 27)) q268 :); have q325 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q249 _ q289) _ (Tropic.Lin.plus _ _ _ _ _ q291 _ q324) :); (Tropic.Lin.finish q8 q42 true q10 true (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 22)) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 43 24)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 43 27)) (Tropic.Pack.spot (Nat.pow 43 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 32)) (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 43 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.spot (Nat.pow 43 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33))))))) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 22))) (Tropic.Pack.spot (Nat.pow 43 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.spot (Nat.pow 43 27))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))))) q325 0
     (@Tropic.checked q8 q42 _ 43 rfl rfl) q276 :) :); have q328 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q327) :); have q329 := (Tropic.Step.cmp_link _ q45 _ _ q328 (Tropic.Step.cmp_z _ _ _ _ q232) :);
     have q330 := (Tropic.Mag.strong _ _ q9 _ _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 0 q11 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) p) q329 :); have q331 := (Tropic.Mag.weak _ _ _ q45 _ _
     (Tropic.spot_intro q8 q42 1 q10 43 rfl rfl) _ _ (Tropic.spot_intro q8 q42 2 q25 43 rfl rfl) q328 (Tropic.Step.cmp_z _ _ _ _ q232) (Tropic.Mag.twoMark q8 q9) :); have q332 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 43 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 43 rfl rfl) q232 q18 _ (Tropic.Mag.plus _ _ _ _ q330 _ q331) (@Tropic.checked q8 q42 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q332 :)
   exact Classical.byContradiction q333)

end Span
end OAI.NumberTheory.RankCircuits.Square
