-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Through
public import OAI.NumberTheory.EllipticRank.Rebase.Spiral

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open VF OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}

theorem dim_image_add_le (f g : X ⟶ₕ Y) (U : X.Sub) :
    ((f+g).image U).dim ≤ (f.image U).dim + (g.image U).dim := by
  have h : (f+g).image U ≤ f.image U ⊔ g.image U := by
    rw [Hom.image_le]
    intro _ x hx
    rw [Hom.mem_preimage, Hom.add_apply]
    exact Sub.mem_sup.mpr ⟨_,f.mem_image_of_mem hx,_,g.mem_image_of_mem hx,rfl⟩
  rw [← Sub.dim_inf_add_sup]
  exact le_add_of_nonneg_of_le (Sub.dim_nonneg _) (Sub.dim_mono h)

variable [C.Rolls]

/-- One free reservoir consumed by two readings:
* full bar images through f;
* h-prefix images through g (on f-kernel);
if a free subbar D doesn't register, both fit in the complementary mass. -/
theorem twin_bound {B h m : G.R} (h₀ : 0 < h) (hB : h ≤ B)
    {D T : X.Sub} (dt : D ≤ T) (fd : D.Free B m)
    (k : T.roll B = ⊥)
    {f : X ⟶ₕ Y} (df : D ≤ f.ker)
    {g : X ⟶ₕ Z} (dg : g.image D ≤ Z.rollKer (B-h)) :
    (f.image T).dim / B + (g.image ((T ⊓ f.ker).roll (B-h))).dim / h ≤
      T.dim / B - m := by
  have b := h₀.trans_le hB
  let S := T ⊓ f.ker
  have i : D.roll (B-h) ≤ S.roll (B-h) ⊓ g.ker := by
    rw [Hom.image_le, Hom.preimage_rollKer, ← Sub.roll_le] at dg
    exact le_inf (Sub.roll_mono _ (le_inf dt df)) dg
  have l : S.roll B = ⊥ := bot_unique ((Sub.roll_mono B inf_le_left).trans k.le)
  have chord : (S.roll (B-h)).dim ≤ h * (S.dim / B) := by
    simpa using Sub.roll_chord l (mul_div_cancel₀ S.dim b.ne').symm
      (sub_nonneg.mpr hB) (show B-h ≤ B by linarith)
  have cost := Sub.dim_mono i
  rw [fd.dim_roll,max_eq_left (sub_nonneg.mpr hB),sub_sub_cancel,max_eq_left h₀.le] at cost
  rw [← f.dim_inf_ker_add_image T]
  have e : (g.image (S.roll (B-h))).dim / h ≤ S.dim/B - m := by
    rw [div_le_iff₀' h₀,mul_sub]
    linarith [g.dim_inf_ker_add_image (S.roll (B-h))]
  rw [add_div]
  unfold S at e
  linarith

end

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Arc-measured image dimension. -/
def heat (p : HPrime) (x : ℝˢ) (U : (z.Vy x p).Sub) (a b : ℝˢ) :=
  ((z.arc p x a b).image U).dim

theorem legal_heat : Legal z.heat := by unfold heat; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                          (Sub.legal_dim J_4) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                          (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                          (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_4) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_4) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_arc z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_4)
  (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))

variable [DigitPage z] {p : HPrime} (hp : z.Has p)
include hp
variable {x : ℝˢ} (hx : z.Width x)
include hx

theorem heat_add (U : (z.Vy x p).Sub) {a b c} (r : SliceOK p a c) (l : a ≤ b) (w : b ≤ c) :
    z.heat p x U a c ≤ z.heat p x U a b + z.heat p x U b c := by
  unfold heat
  rw [show z.arc p x a c = z.arc p x a b + z.arc p x b c by
    rw [← z.arc_step hp hx r.1 l w r.2.2,RadialView.slice]; abel]
  exact dim_image_add_le ..

theorem heat_zero (U : (z.Vy x p).Sub) {a} (ha : 0 < a) : z.heat p x U a a = 0 := by
  rw [heat,(z.arc_on hp hx ha).left, Sub.dim_eq_zero]
  apply bot_unique
  rw [Hom.image_le]
  intro _ _ _
  simp

theorem heat_compl (U : (z.Vy x p).Sub) {a b} (r : SliceOK p a b) :
    U.dim ≤ z.heat p x U a b + z.heat p x U b (a*p.num) := by
  apply le_trans _ (z.heat_add hp hx U (SliceOK.shell p r.1) r.2.1 r.2.2)
  rw [heat,(z.arc_on hp hx r.1).right,image_identity]

end Plates

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
include u

/-- Reservoir after reducing the cold kernel. -/
theorem capacity {p} (hp : z.Has p) {w s}
    (hs : z.Extra s) (e : w = s.t * p.log) (hw : z.Width w) (w₂ : w ≤ z.loft^2) :
    ∃ (m : z.G.R) (D : (z.Vy w p).Sub),
      D ≤ z.bind U p w ∧ D.Free z.B m ∧
      z.mass U * z.G.res w - m ≤ z.mass U * z.G.res s.mu ∧
      ∀ x h, z.Width x → x ≤ w → 0 ≤ h → h ≤ z.bar →
        z.G.res (x+h*s.b) < z.G.res w →
        ((z.arc p x s.a s.b).comp (z.cut p w x)).image D ≤ (z.Vy x p).rollIm (z.G.res h) := by
  let E := z.restrict U w ⊓ (z.ev s w).ker
  refine ⟨E.dim,z.onMiddle p E, z.onMiddle_mono p inf_le_left,z.free_onMiddle hp E,?_,?_⟩
  · have v := Sub.dim_mono (u.ev_extra hs hw.1 w₂)
    have mu : z.Width s.mu := by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q2 := z.toParams
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       let q6 := Scale.v (Params.d q2)
       let q7 := Slot.t s * Slot.ell s
       let q8 := Tropic.Step.one q5
       let q10 := Tropic.Step.zero q5
       have q12 := fun (q9 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q10 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q9)
       let q14 := HB.ell (Slot.I s)
       have q16 := fun (q13 : ¬Tropic.Good q5 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q10 q14) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q13)
       have q17 := Tropic.Step.prod_sign q5 (Slot.t s) q14 q7 rfl false false (Classical.byContradiction q12) (Classical.byContradiction q16)
       let q20 := Tropic.Step.two q5
       let q21 := q2.toSettings
       let q22 := Scale.v q21.G
       have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q22 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
       have q24 := Tropic.Step.cmp_link q5 (Scale.v q21.sharp) q22 q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
       let q25 := Params.loft q2
       let q26 := Tropic.Op.sub q5 (Slot.t s) q25
       let q27 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q7) fun h => Slot.t s)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q14) fun h => q25)
         (Tropic.fork q5 5 (fun h => q26) fun h => Tropic.Op.sub q5 q8 q14)) }
       have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q27 0 q8 13 rfl rfl)
       have q29 := Tropic.Mag.ofUnit _ _ q6 _ (Tropic.Mag.negUnit _ _ _ q28)
       have q32 := fun (q30 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q10 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q30)
       have q35 := fun (q33 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q10 q14) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q14 true q33)
       have q36 := Tropic.Step.prod_nz q5 (Slot.t s) q14 q7 rfl q32 q35
       have q37 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q27 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q7 13 rfl rfl) rfl q36
       have q38 := Tropic.Mag.ofUnit _ _ q6 _ q37
       have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Params.basic q2)) q25 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.loft_gaps q2)))
       have q40 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 4 q25 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 0 q8 13 rfl rfl) (@Plates.loft_mod _ qi1) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rootMark q5 q6)
       have q43 := @Iff.mp _ (Tropic.Good q5 true true q26) (Tropic.Op.leSub q5 (Slot.t s) q25) (@And.left _ _ hs)
       have q44 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q5 q27 5 q26 13 rfl rfl) q43
       have q48 := fun (q41 : ¬Tropic.Promo q5 true (Slot.t s) q25) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q27 4 q25 13 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus q5 q27 true (Slot.t s) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 13 4))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q27 _ _ _ (@Tropic.Lin.radd q5 q27 q26 _
         (@Tropic.spot_intro q5 q27 5 q26 13 rfl rfl) q25 _ (Tropic.spot_intro q5 q27 4 q25 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 2 (Slot.t s) 13 rfl rfl) (@Tropic.Op.subRow q5 _ q25))) _ q45 :);
         (Tropic.Lin.finish q5 q27 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q27 2 (Slot.t s) 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
            (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q46 0
            (@Tropic.checked q5 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q10 (Slot.t s)) (Slot.t_pos s)) :)
       have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
       have q50 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q27 2 (Slot.t s) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 4 q25 13 rfl rfl) q49 q32 (Tropic.Mag.twoMark q5 q6)
       have q52 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 6 _ 13 rfl rfl) q14 _ (Tropic.spot_intro q5 q27 3 q14 13 rfl rfl) q8 _
         (Tropic.spot_intro q5 q27 0 q8 13 rfl rfl) (@Tropic.Op.subRow q5 q8 q14)))
       have q56 := fun (q54 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q8 q14)) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q5 q14 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q14) (@Tropic.Step.sign_cover q5 _ q54))
       have q57 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q27 6 _ 13 rfl rfl) (Classical.byContradiction q56)
       have q60 := fun (q51 : ¬Tropic.Cmp q5 q20 q14 q8) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 0 q8 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 6)) q57 :); (Tropic.Lin.finish q5 q27 true q14 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q5 q27 3 q14 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0
                                                                           (@Tropic.checked q5 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q10 q14) (HB.ell_pos (Slot.I s))) :)
       have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 3 q14 13 rfl rfl) _ _ (Tropic.spot_intro q5 q27 0 q8 13 rfl rfl) (Classical.byContradiction q60) q35 (Tropic.Mag.twoMark q5 q6)
       have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
       have q63 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q38) _ q62
       have q65 := fun (q1 : ¬Params.Width q2 (Slot.mu s)) => have q19 := (fun (q3 : Tropic.Cmp q5 q6 q7 q8) => have q18 := (@And.intro (0 ≤ Slot.mu s) (Scale.Mod (Params.d q2) (Slot.mu s)) q17 q3 :); (q1 q18 :) :);
         have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q19 q24 _ q63 (@Tropic.checked q5 q27 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
       exact Classical.byContradiction q65)
    rw [u.dim_restrict mu] at v
    rw [← u.dim_restrict hw, ← (z.ev s w).dim_inf_ker_add_image, add_sub_cancel_left]
    exact v
  · intro x h hx xw h₀ hb j
    obtain ⟨_,a⟩ := Rooted.has_air (z := z)
    exact le_trans (Hom.image_mono _ (z.onMiddle_mono p inf_le_right))
      (a.aux_spec hs hp e hx.1 h₀ hb j xw)

set_option maxHeartbeats 4000000 in
/-- In the final width-1 segment the second reading captures an arc
through h; the first reading reads nothing. -/
theorem second_reading {p} (hp : z.Has p) {x w a}
    (hx : z.Width x) (hw : z.Width w) (h : x+1 ≤ w)
    (ha : 0 < a) (b t) :
    let f y := (z.arc p y a b).comp (z.cut p w y)
    z.heat p 1 ((z.bind U p 1).roll t) a b ≤
      ((f (x+1)).image ((z.bind U p w ⊓ (f x).ker).roll t)).dim := by
  intro f
  let g := z.cut p w (x+1)
  let S := z.bind U p w ⊓ (f x).ker
  let v := z.vy p 1 (x+1) (z.powMat p (z.step p x))
  have h₁ : z.Width 1 := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                             have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                             let q13 := q2.toSettings
                             have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                             have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                             have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                             have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                               (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                             exact Classical.byContradiction q19)
  have hy : z.Width (x+1) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := x + 1
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 let q10 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }
                                 have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                 have q12 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                 have q13 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) (@And.left _ _ hx)
                                 let q17 := Tropic.Step.two q6
                                 let q18 := q2.toSettings
                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q17 (Scale.v q18.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                 have q22 := fun (q16 : Tropic.Good q6 true true q7) => have q20 := (Tropic.Step.sign_zero q6 q7 (@And.left _ _ h₁) q16 :);
                                   (Tropic.Step.cmp_link q6 (Scale.v q18.sharp) (Scale.v q18.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q19) q20 :)
                                 have q24 := fun (q9 : ¬Tropic.Promo q6 true q7 q3) => have q14 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) q9 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 7 2)) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q14 :);
                                   (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 7 0)) (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 1))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q15) 0 (@Tropic.checked q6 q10 _ 7 rfl rfl) q22 :)
                                 have q26 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.sign_cover _ _ q8)
                                 have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                                 have q32 := Tropic.Step.cmp_link _ q17 _ _ q31 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19))
                                 have q40 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24)
                                 have q47 := fun (q1 : ¬Params.Width q2 q3) => have q28 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q27 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                   (Classical.byContradiction q26) q4 :); (q1 q27 :) :); have q35 := (fun (q30 : Tropic.Cmp q6 q17 q3 q7) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) q30 q32 (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) q28 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19)) _ q33 (@Tropic.checked q6 q10 _ 7 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) q35 :); have q42 := (fun (q29 : ¬Tropic.Cmp q6 q17 q3 x) =>
                                   have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) q29 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q36
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q10 _ q3 _ q11) _ q38 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot
                                   (Nat.pow 7 1)) (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q39 0
                                   (@Tropic.checked q6 q10 _ 7 rfl rfl) q40 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q32 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) (@And.right _ _ hx) q43 (@Tropic.Mag.rootMark q6 _) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
                                   (@Tropic.Mag.weak q6 q10 _ q17 q3 _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) x _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) (Classical.byContradiction q42) q32 (Tropic.Mag.twoMark q6 (Scale.v
                                   (Params.d q2)))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) q28 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _
                                   (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19)) _ q45 (@Tropic.checked q6 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
                                 exact Classical.byContradiction q47)
  have yw : x+1 ≤ₐ[z.sharp.v] w := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := Scale.v q2.sharp
                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                       let q7 := Tropic.Step.two q6
                                       let q8 := x + 1 - w
                                       let q9 := max q8 0
                                       let q10 := Tropic.Op.sub q6 q9 q8
                                       let q11 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2 (fun h => q9) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 q9
                                         (Tropic.Step.zero q6)) fun h => Tropic.Step.zero q6)) }
                                       have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Op.subRow q6 q9 q8)
                                       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl)
                                         (@Tropic.Op.subRow q6 q9 _))
                                       have q14 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                       have q15 := Tropic.spot_intro q6 q11 4 (Tropic.Step.zero q6) 11 rfl rfl
                                       have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                       have q17 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 (Tropic.Step.of_zero _ _ false q16)
                                       have q18 := Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.spot (Nat.pow 11 4)) q17
                                       have q20 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) (Tropic.Op.maxY q6 q8 (Tropic.Step.zero q6))
                                       let q27 := Tropic.Step.one q6
                                       let q29 := q2.bar
                                       have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q29 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q31 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q29 q27 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                       have q54 := fun (q1 : ¬AlmostLE q3 (x + 1) w) => have q28 := (fun (q26 : ¬Tropic.Cmp q6 q3 q27 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q28) q31 :); have q39 := (fun (q33 : ¬Tropic.Good q6 false false q10) => have q34 := (Tropic.Op.maxComp q6 q8 (Tropic.Step.zero q6) q33 :);
                                         have q35 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                         (Tropic.Lin.ofGood _ _ false q9 true _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _
                                         (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 3 _ 11 rfl rfl) _ _ q15 q9 _ (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (@Tropic.Op.subRow q6 q9 _))) _ q36 :);
                                         (Tropic.Lin.finish q6 q11 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 3))))) q37 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q41 := (fun (q25 : Tropic.Cmp q6 q7 q9 q10) => Tropic.Step.cmp_link _ _ _ _ q25 q32
                                         (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q41 :); have q46 := (fun (q23 : ¬Tropic.Cmp q6 q7 q9 q8) =>
                                         have q24 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q11 1 q8 11 rfl rfl) q23 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q24
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q9 _ q12) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _
                                         (Tropic.spot_intro q6 q11 2 q9 11 rfl rfl) _ q44 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q32 :) :); have q49 := (fun (q22 : Tropic.Good q6 true false q8) => have q47 := (Tropic.Step.sign_zero _ _ q22
                                         (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ w) h) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 q47 :) :); have q51 := (fun (q4 : ¬Tropic.Cmp q6 q7 q8 q10) =>
                                         have q19 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q11 0 q10 11 rfl rfl) q4 :); have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q19
                                         (Tropic.Pack.spot (Nat.pow 11 3)) q20 :); (Tropic.Lin.finish q6 q11 true q8 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q6 _ 1 q8 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q21) 0 (@Tropic.checked q6 q11 _ 11 rfl rfl) q49 :) :);
                                         have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q52 (Classical.byContradiction q39) :)
                                       exact Classical.byContradiction q54)
  have e : 1 + z.fare p (z.step p x) =ₐ[z.sharp.v] x+1 := by (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := z.toParams
                                                              let q3 := q2.toSettings
                                                              let q4 := Scale.v q3.sharp
                                                              let q5 : (Hy ℤ) := hnatCast (Params.step q2 p x)
                                                              let q6 := Params.fare q2 p q5
                                                              let q7 := 1 + q6
                                                              have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                              let q10 := HPrime.log p
                                                              let q11 : (Hy ℝ) := hnatCast q3.n
                                                              let q12 := hintCast q5 * q10 / q11
                                                              let q13 := Tropic.Op.sub q9 x q12
                                                              let q14 := max x 0
                                                              let q15 := Tropic.Op.sub q9 q14 x
                                                              let q16 := q10 / q11
                                                              let q17 := q14 + q16
                                                              let q18 := Tropic.Op.sub q9 q12 q17
                                                              let q19 := Tropic.Step.zero q9
                                                              let q20 := Tropic.Op.sub q9 q14 q19
                                                              let q21 : (Hy ℝ) := hnatCast q3.T
                                                              let q22 := q21 ^ 4
                                                              let q23 := Tropic.Step.one q9
                                                              let q24 := Tropic.Op.inv q9 q11
                                                              let q25 := q7 - (x + 1)
                                                              let q26 := Scale.v (Params.d q2)
                                                              let q27 := q3.bar
                                                              let q28 := Scale.v q3.h
                                                              have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q30 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                              let q31 := Tropic.Op.inv q9 2
                                                              let q32 := Tropic.Op.sub q9 q30 q10
                                                              let q33 : (Tropic.Basis q9) := { base := 33, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q12)
                                                                                                 fun h => x)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q15) fun h => q14) (Tropic.fork q9 5 (fun h => q16) fun h => q17)))
                                                                                                 (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => q18) (Tropic.fork q9 8 (fun h => q20) fun h => q19)) (Tropic.fork q9 11 (Tropic.fork q9 10
                                                                                                 (fun h => q22) fun h => q11) (Tropic.fork q9 12 (fun h => q23) fun h => q24)))) (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14
                                                                (fun h => q25) (Tropic.fork q9 15 (fun h => q10) fun h => q21)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q26) fun h => Tropic.Step.cost q9 q26) (Tropic.fork q9 19
                                                                (fun h => q27) fun h => q28))) (Tropic.fork q9 23 (Tropic.fork q9 21 (fun h => Tropic.Step.cost q9 q28) (Tropic.fork q9 22 (fun h => Scale.v q3.G) fun h => q30))
                                                                (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => q31) fun h => q32) (Tropic.fork q9 26 (fun h => q7) fun h => x + 1)))) }
                                                              have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 0 q13 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q12 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 x 33 rfl rfl)
                                                                (Tropic.Op.subRow q9 x q12)
                                                              have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 3 q15 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 x 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 4 q14 33 rfl rfl)
                                                                (Tropic.Op.subRow q9 q14 x)
                                                              have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 4 q14 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl) _ _
                                                                (Tropic.spot_intro q9 q33 6 q17 33 rfl rfl) rfl
                                                              have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 q17 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q12 33 rfl rfl)
                                                                (Tropic.Op.subRow q9 q12 q17)
                                                              have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
                                                              have q39 := @Iff.mp (x ≤ q6) (Tropic.Good q9 true true q13) (Tropic.Op.leSub q9 x q12) (@And.left _ _ (@And.right _ _ (@Params.fare_step_trigger q2 p x)))
                                                              have q40 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q33 0 q13 33 rfl rfl) q39
                                                              have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q40
                                                              have q43 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.rzNeg q9 q33 _ q35) _ (@Tropic.Lin.radd q9 q33 q20 _
                                                                (@Tropic.spot_intro q9 q33 8 q20 33 rfl rfl) q19 _ (@Tropic.spot_intro q9 q33 9 q19 33 rfl rfl) q14 _ (Tropic.spot_intro q9 q33 4 q14 33 rfl rfl)
                                                                (@Tropic.Op.subRow q9 q14 q19)))
                                                              have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
                                                              have q45 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q33 9 q19 33 rfl rfl) q44
                                                              have q46 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q45
                                                              have q47 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q9 q33 2 x 33 rfl rfl) (@And.left _ _ hx)
                                                              have q55 := fun (q42 : ¬Tropic.Good q9 false false q15) => have q48 := (Tropic.Step.of_zero _ q20 true (Tropic.Op.maxComp q9 x q19 q42) :);
                                                                have q49 := (Tropic.Lin.ofGood q9 q33 true q15 true q20 (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.spot_intro q9 q33 8 q20 33 rfl rfl) q48 :);
                                                                have q50 := (Tropic.Lin.plus q9 q33 true q15 (Tropic.Pack.spot (Nat.pow 33 2)) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q49 :); have q53 := (fun
                                                                (q51 : Tropic.Good q9 true true q15) => have q52 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxX q9 x q19) q51 :); (q42 q52 :) :);
                                                                (Tropic.Lin.finish q9 q33 true q15 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q9 q33 3 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 33 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 33 8))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 0 (@Tropic.checked q9 q33 _ 33 rfl rfl) q53 :)
                                                              have q56 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q55)
                                                              have q57 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q9 q33 3 q15 33 rfl rfl) q56
                                                              let q59 := Tropic.Step.two q9
                                                              have q61 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q21 q23) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                              have q63 := fun (q60 : Tropic.Good q9 false false q22) => have q62 := (@Iff.mp (Tropic.Good q9 false false q22) (Tropic.Good q9 false false q21)
                                                                (Tropic.Step.pow_zero_link q9 q21 q22 3 rfl) q60 :); (Tropic.Step.cmp_z _ _ _ _ q61 q62 :)
                                                              have q64 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl)
                                                              let q65 := Scale.v q3.u
                                                              let q66 := Scale.v q3.r
                                                              let q67 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q4 q65) q26) q66) q28
                                                              have q68 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q64) 4
                                                              have q69 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q11 q22) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                              have q70 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q33 11 q11 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q24 33 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q69)
                                                              have q71 := Tropic.Mag.ofUnit _ _ q67 _ (Tropic.Mag.negUnit _ _ _ q70)
                                                              have q74 := @Iff.mp _ (¬Tropic.Cmp q9 q65 q27 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                              have q75 := Tropic.Step.cmp_link q9 q66 q27 q23 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q74)
                                                              have q76 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q67 _ q66 (@Tropic.Mag.leftMark q9 q67 _ q28 (@Tropic.Mag.rootMark q9 q67)))
                                                              have q79 := Tropic.Op.scaleMul _ _ _ q30 _ _ (Tropic.Op.divRow q9 q23 2) (Tropic.Op.oneRow q9)
                                                              have q80 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 23 q30 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 24 q31 33 rfl rfl) _ _ q79
                                                              have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 25 q32 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 15 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 23 q30 33 rfl rfl)
                                                                (Tropic.Op.subRow q9 q30 q10)
                                                              have q82 := Tropic.Lin.ofZero _ _ true q31 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q81)
                                                              have q84 := @Iff.mp _ (Tropic.Good q9 true true q32) (Tropic.Op.leSub q9 q30 q10) (And.left (HPrime.log_bounds p))
                                                              have q85 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q9 q33 25 q32 33 rfl rfl) q84
                                                              have q87 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                              have q89 := fun (q78 : ¬Tropic.Promo q9 true q31 q10) => have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 15 q10 33 rfl rfl) q78 :);
                                                                have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))) q85 :);
                                                                (Tropic.Lin.finish q9 q33 true q31 true (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.spot_intro q9 q33 24 q31 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 24)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q86) 0 (@Tropic.checked q9 q33 _ 33 rfl rfl)
                                                                   (Tropic.Op.scalePos _ _ _ _ q87) :)
                                                              have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
                                                              have q93 := fun (q91 : Tropic.Good q9 false false q31) => Tropic.Op.scalePos _ _ _ _ q87 (Tropic.Step.of_zero _ _ true q91)
                                                              have q96 := fun (q94 : Tropic.Good q9 false false q24) => Tropic.Step.cmp_z _ _ _ _ q69 (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q11 q24 rfl _ _) q94)
                                                              have q97 := Tropic.Step.prod_nz q9 q10 q24 q16 (Tropic.Op.divRow q9 q10 q11) (Tropic.Step.cmp_link _ q59 _ _ q90 q93) q96
                                                              have q98 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q33 15 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q24 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl)
                                                                (Tropic.Op.divRow q9 q10 q11) q97
                                                              have q101 := Tropic.Mag.ofUnit _ _ q67 _ (@Tropic.Mag.negUnit q9 q33 _ (@Tropic.Mag.ofPow q9 q33 q21 _ (@Tropic.spot_intro q9 q33 16 q21 33 rfl rfl) q22 _
                                                                (Tropic.spot_intro q9 q33 10 q22 33 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q9 q4 q21 q23 q61)))
                                                              have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 15 q10 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) (@Tropic.Op.impApp _ _
                                                                (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q59 _ _ q90 q93) (Tropic.Mag.rightMark _ _ _ _ q76)
                                                              have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q23 _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) q12 _
                                                                (Tropic.spot_intro q9 q33 1 q12 33 rfl rfl) q7 _ (@Tropic.spot_intro q9 q33 26 q7 33 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 x _
                                                                (Tropic.spot_intro q9 q33 2 x 33 rfl rfl) q23 _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 27 _ 33 rfl rfl) rfl) _
                                                                (@Tropic.Lin.radd q9 q33 q25 _ (Tropic.spot_intro q9 q33 14 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 27 _ 33 rfl rfl) q7 _ (@Tropic.spot_intro q9 q33 26 q7 33 rfl rfl)
                                                                (@Tropic.Op.subRow q9 q7 _)))
                                                              have q105 := Tropic.Lin.rzPlus _ _ _ q104 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.rzNeg q9 q33 _ q35) _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.rzNeg q9 q33 _ q36) _
                                                                (@Tropic.Lin.rzNeg q9 q33 _ q37)))
                                                              have q117 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q67 _ q66 (@Tropic.Mag.leftMark q9 q67 _ q28 (@Tropic.Mag.rootMark q9 q67)))
                                                              have q118 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 18 _ 33 rfl rfl) q117
                                                              have q119 := @Iff.mp _ (¬Tropic.Cmp q9 q65 q26 q23) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))
                                                              have q120 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q9 q33 17 q26 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 18 _ 33 rfl rfl) (Tropic.Step.cost_lb q9 q26)
                                                                (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q9 q67)
                                                              have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q64) _ (Tropic.Mag.plus _ _ _ _ q118 _ q120)
                                                              have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 17 q26 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.left _ _ (@Params.gaps_d q2))) q75 _ q121 (@Tropic.checked q9 q33 _ 33 rfl rfl)
                                                              have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 19 q27 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                (Tropic.Step.cmp_z _ _ _ _ q74) (@Tropic.Mag.rightMark q9 q67 _ q66 (@Tropic.Mag.leftMark q9 q67 _ q28 (@Tropic.Mag.rootMark q9 q67)))
                                                              have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 19 q27 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.right _ _ (@Params.gaps_d q2))) q75 _ q123 (@Tropic.checked q9 q33 _ 33 rfl rfl)
                                                              have q126 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q33 21 _ 33 rfl rfl) (@Tropic.Mag.rightMark q9 q67 _ q28 (@Tropic.Mag.rootMark q9 q67))
                                                              have q127 := @Iff.mp _ (¬Tropic.Cmp q9 q66 q28 q23) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                              have q128 := Tropic.Mag.weak _ _ _ q59 _ _ (Tropic.spot_intro q9 q33 20 q28 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 21 _ 33 rfl rfl) (Tropic.Step.cost_lb q9 q28)
                                                                (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q9 q67)
                                                              have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q64) _ (Tropic.Mag.plus _ _ _ _ q126 _ q128)
                                                              have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 20 q28 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.right _ _ (@Settings.on_h q3))) q75 _ q129 (@Tropic.checked q9 q33 _ 33 rfl rfl)
                                                              have q131 := @Iff.mp _ (¬Tropic.Cmp q9 q28 (Scale.v q3.G) q23) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                              have q132 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q33 22 _ 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) (@And.right _ _ (@And.right _ _
                                                                (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q131) (Tropic.Mag.leftMark _ _ _ _ q76)
                                                              have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 22 _ 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.left _ _ (@Settings.on_h q3))) q75 _ q132 (@Tropic.checked q9 q33 _ 33 rfl rfl)
                                                              have q153 := @Iff.mp (q6 ≤ q17) (Tropic.Good q9 true true q18) (Tropic.Op.leSub q9 q12 q17) (@And.right _ _ (@And.right _ _ (@Params.fare_step_trigger q2 p x)))
                                                              have q157 := fun (q1 : ¬AlmostEq q4 q7 (x + 1)) => have q73 := (fun (q72 : ¬Tropic.Cmp q9 q4 q23 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q72) :);
                                                                have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 14 q25 33 rfl rfl) (Classical.byContradiction q73) q75
                                                                (Tropic.Mag.leftMark _ _ _ _ q76) :); have q99 := (Tropic.Mag.plus _ _ _ _ q77 _ (Tropic.Mag.ofUnit _ _ q67 _ q98) :); have q100 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.plus _ _ _ _ q68 _ q71) _ q99 :); have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q73) q75 :); have q109 := (fun
                                                                (q106 : Tropic.Cmp q9 q59 q25 q15) => Tropic.Step.cmp_link _ _ _ _ q106 q107 (Classical.byContradiction q55) :); have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                (Tropic.spot_intro q9 q33 3 q15 33 rfl rfl) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q25 _ q105) (Tropic.Pack.spot (Nat.pow 33 3)) q110 :);
                                                                have q135 := (fun (q112 : Tropic.Cmp q9 q59 q25 q16) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 14 q25 33 rfl rfl) _ _
                                                                (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl) q112 q107 (Tropic.Mag.twoMark q9 q67) :); have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q33 q67 _
                                                                (@Tropic.Mag.strong q9 q33 q67 q4 q23 _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) q21 _ (@Tropic.spot_intro q9 q33 16 q21 33 rfl rfl) q61 q75) 4) _ q113 :);
                                                                have q115 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q102) _ q114 :); have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q9 q33 10 q22 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 11 q11 33 rfl rfl) q69 q63 _ (Tropic.Mag.plus _ _ _ _ q100 _ q115)
                                                                (@Tropic.checked q9 q33 _ 33 rfl rfl) :); have q125 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q122) q124 :); have q134 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q125 q130) q133 :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl) q135 :); have q140 := (fun (q103 : ¬Tropic.Cmp q9 q59 q25 q18) => have q137 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                (Tropic.spot_intro q9 q33 7 q18 33 rfl rfl) q103 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 5)) q136 (Tropic.Pack.spot (Nat.pow 33 7)) q137 :);
                                                                (Tropic.Lin.finish q9 q33 false q25 false (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.spot_intro q9 q33 14 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 33 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 12)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 27)))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
                                                                (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))))) (Tropic.Pack.spot
                                                                (Nat.pow 33 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q138) 0
                                                                (@Tropic.checked q9 q33 _ 33 rfl rfl) q107 :) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 14 q25 33 rfl rfl) _ _
                                                                (Tropic.spot_intro q9 q33 7 q18 33 rfl rfl) (Classical.byContradiction q140) q107 (Tropic.Mag.twoMark q9 q67) :); have q142 := (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q140) q107 :); have q149 := (fun (q58 : Tropic.Cmp q9 q59 q18 q16) => have q143 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                (Tropic.spot_intro q9 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl) q58 q142 (Tropic.Mag.twoMark q9 q67) :); have q144 := (Tropic.Mag.plus _ _ _ _
                                                                (@Tropic.Mag.times q9 q33 q67 _ (@Tropic.Mag.strong q9 q33 q67 q4 q23 _ (Tropic.spot_intro q9 q33 12 q23 33 rfl rfl) q21 _
                                                                (@Tropic.spot_intro q9 q33 16 q21 33 rfl rfl) q61 q75) 4) _ (Tropic.Mag.plus _ _ _ _ q141 _ q143) :); have q145 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.plus _ _ _ _ q101 _ q102) _ q144 :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 10 q22 33 rfl rfl) _ _
                                                                (Tropic.spot_intro q9 q33 11 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q63 _ (Tropic.Mag.plus _ _ _ _ q100 _ q145)
                                                                (@Tropic.checked q9 q33 _ 33 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q146 q122) q124 :); have q148 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q147 q130) q133 :); (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                (Tropic.spot_intro q9 q33 5 q16 33 rfl rfl) q149 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q57 (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 33 5))) q150 :); have q155 := (fun (q152 : Tropic.Good q9 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q107
                                                                (Tropic.Step.sign_zero _ _ q152 q153) :); (Tropic.Lin.finish q9 q33 true q18 false (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                                             (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7))
                                                                                                             (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 33 5))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q151) 0 (@Tropic.checked q9 q33 _ 33 rfl rfl) q155 :)
                                                              exact Classical.byContradiction q157)
  have i : v.Injective := z.vy_power_inj hp h₁ hy (by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := z.toParams
                                                       let q3 := q2.toSettings
                                                       let q4 := Scale.v q3.sharp
                                                       let q5 : (Hy ℤ) := hnatCast (Params.step q2 p x)
                                                       let q6 := Params.fare q2 p q5
                                                       let q7 := 1 + q6
                                                       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                       let q10 := Tropic.Step.one q9
                                                       let q11 := q7 - (x + 1)
                                                       let q12 := max q11 0
                                                       let q13 := Tropic.Op.sub q9 q12 q11
                                                       let q14 := Tropic.Step.zero q9
                                                       let q15 : (Tropic.Basis q9) := { base := 23, env := Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => hintCast q5 * HPrime.log p / hnatCast q3.n)
                                                                                          (Tropic.fork q9 2 (fun h => q7) (Tropic.fork q9 3 (fun h => x) fun h => x + 1))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => q11) (Tropic.fork q9 6
                                                         (fun h => q13) fun h => q12)) (Tropic.fork q9 8 (fun h => Tropic.Op.sub q9 q12 q14) (Tropic.fork q9 9 (fun h => q14) fun h => Tropic.Op.sub q9 x
                                                         (hintCast q5 * HPrime.log p / hnatCast q3.n)))) }
                                                       have q16 := Tropic.spot_intro q9 q15 1 (hintCast q5 * HPrime.log p / hnatCast q3.n) 23 rfl rfl
                                                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 0 q10 23 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q9 q15 2 q7 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                                       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 3 x 23 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q10 23 rfl rfl) _ _ (Tropic.spot_intro q9 q15 4 (x + 1) 23 rfl rfl) rfl
                                                       have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q15 4 (x + 1) 23 rfl rfl) _ _ (Tropic.spot_intro q9 q15 2 q7 23 rfl rfl)
                                                         (Tropic.Op.subRow q9 q7 (x + 1))
                                                       have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                                       have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q15 _ (@Tropic.Lin.radd q9 q15 q13 _ (@Tropic.spot_intro q9 q15 6 q13 23 rfl rfl) q11 _
                                                         (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 q15 7 q12 23 rfl rfl) (@Tropic.Op.subRow q9 q12 q11))) _ (@Tropic.Lin.rzPlus q9 q15 _
                                                         (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 8 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q9 q15 9 q14 23 rfl rfl) q12 _ (@Tropic.spot_intro q9 q15 7 q12 23 rfl rfl)
                                                         (@Tropic.Op.subRow q9 q12 q14)) _ (@Tropic.Lin.radd q9 q15 _ _ (@Tropic.spot_intro q9 q15 10 _ 23 rfl rfl) _ _ q16 x _ (Tropic.spot_intro q9 q15 3 x 23 rfl rfl)
                                                         (@Tropic.Op.subRow q9 x _)))
                                                       have q22 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                                       have q23 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                       have q24 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q9 q15 9 q14 23 rfl rfl) q23
                                                       have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q24
                                                       let q27 := Tropic.Step.two q9
                                                       let q31 := q3.bar
                                                       have q32 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q31 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                       have q33 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q31 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q32)
                                                       have q46 := @Iff.mp (x ≤ q6) (Tropic.Good q9 true true (Tropic.Op.sub q9 x (hintCast q5 * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q9 x _) (@And.left _ _ (@And.right _ _
                                                         (@Params.fare_step_trigger q2 p x)))
                                                       have q47 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q15 10 _ 23 rfl rfl) q46
                                                       have q54 := fun (q1 : ¬AlmostLE q4 q7 (x + 1)) => have q30 := (fun (q29 : ¬Tropic.Cmp q9 q4 q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                                         (Classical.byContradiction q30) q33 :); have q36 := (fun (q28 : Tropic.Cmp q9 q27 q12 q11) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q9 q15 0 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q28 q34) _
                                                         (@Tropic.Mag.plus q9 q15 q4 _ (@Tropic.Mag.weak q9 q15 q4 q4 q10 _ (Tropic.spot_intro q9 q15 0 q10 23 rfl rfl) q12 _ (Tropic.spot_intro q9 q15 7 q12 23 rfl rfl)
                                                         (Classical.byContradiction q30) q33 (@Tropic.Mag.rootMark q9 q4)) _ (@Tropic.Mag.weak q9 q15 q4 q27 q12 _ (Tropic.spot_intro q9 q15 7 q12 23 rfl rfl) q11 _
                                                         (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) q28 q34 (@Tropic.Mag.twoMark q9 q4))) (@Tropic.checked q9 q15 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :);
                                                         have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) q36 :); have q42 := (fun (q26 : ¬Tropic.Cmp q9 q27 q12 q13) =>
                                                         have q38 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q15 6 q13 23 rfl rfl) q26 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 5))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q15 _ q12 _
                                                         (@Tropic.Lin.radd q9 q15 q13 _ (@Tropic.spot_intro q9 q15 6 q13 23 rfl rfl) q11 _ (Tropic.spot_intro q9 q15 5 q11 23 rfl rfl) q12 _ (Tropic.spot_intro q9 q15 7 q12 23 rfl rfl)
                                                         (@Tropic.Op.subRow q9 q12 q11))) _ q39 :); (Tropic.Lin.finish q9 q15 false q12 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q9 q15 7 q12 23 rfl rfl) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) q40 0 (@Tropic.checked q9 q15 _ 23 rfl rfl) q34 :) :);
                                                         have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q34 :); have q44 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q12 q14) true
                                                         (Tropic.Op.maxComp q9 q11 q14 q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q9 q15 8 _ 23 rfl rfl) q44 :); have q48 := (Tropic.Lin.plus _ _ _ _
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q47 :); have q52 := (fun (q49 : Tropic.Good q9 true true q13) =>
                                                         have q50 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q9 q11 q14) q49 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q34 q50 :) :);
                                                         (Tropic.Lin.finish q9 q15 true q13 true (Tropic.Pack.spot (Nat.pow 23 6)) (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q25 _ q48) 0 (@Tropic.checked q9 q15 _ 23 rfl rfl) q52 :)
                                                       exact Classical.byContradiction q54))
  have piece : v.image (z.bind U p 1) ≤ g.image S := by
    unfold v
    rw [← (u.cut_split hp hx h₁ hy (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toSettings
                                        let q3 := Scale.v q2.sharp
                                        let q4 := x + 1
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        have q7 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 0 (q4 - q4) 5 rfl rfl
                                        have q8 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q4 - q4) fun h => q4 }) 1 q4 5 rfl rfl
                                        have q9 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q8 (Tropic.Op.subRow q6 q4 q4)
                                        have q10 := Tropic.Lin.ofZero _ _ false (q4 - q4) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                        let q12 := Tropic.Step.one q6
                                        let q14 := q2.bar
                                        have q15 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                        have q16 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q14 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                        have q19 := fun (q1 : ¬AlmostEq q3 q4 q4) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q3 q12 (q4 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q17 := (Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction q13) q16 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q10 0 (@Tropic.checked q6 _ _ 5 rfl rfl) q17 :)
                                        exact Classical.byContradiction q19)) (e := z.step p x) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     let q2 := z.toParams
                                                                                                     let q3 := q2.toSettings
                                                                                                     let q4 := Scale.v q3.sharp
                                                                                                     let q5 : (Hy ℤ) := hnatCast (Params.step q2 p x)
                                                                                                     let q6 := Params.fare q2 p q5
                                                                                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                                     let q10 := x - q6
                                                                                                     let q11 := 1 + q6
                                                                                                     let q12 := q11 - (x + 1)
                                                                                                     let q13 := Tropic.Step.one q9
                                                                                                     let q14 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q12) (Tropic.fork q9 1 (fun h => q13)
                                                                                                                                        fun h => q10)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => hintCast q5 * HPrime.log p / hnatCast q3.n)
                                                                                                       fun h => x) (Tropic.fork q9 5 (fun h => x + 1) fun h => q11)) }
                                                                                                     have q15 := Tropic.spot_intro q9 q14 3 (hintCast q5 * HPrime.log p / hnatCast q3.n) 15 rfl rfl
                                                                                                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 1 q13 15 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q9 q14 6 q11 15 rfl rfl)
                                                                                                       (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                                                     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q14 0 q12 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 5 (x + 1) 15 rfl rfl) _ _
                                                                                                       (Tropic.spot_intro q9 q14 6 q11 15 rfl rfl) (Tropic.Op.subRow q9 q11 (x + 1))
                                                                                                     have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                                                                                     have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 _ _ (@Tropic.Lin.radd q9 _ q10 _ (@Tropic.spot_intro q9 _ 2 q10 15 rfl rfl) _ _
                                                                                                       (@Tropic.spot_intro q9 _ 3 _ 15 rfl rfl) x _ (@Tropic.spot_intro q9 _ 4 x 15 rfl rfl) (@Tropic.Op.subRow q9 x _)) _
                                                                                                       (@Tropic.Lin.radd q9 _ x _ (@Tropic.spot_intro q9 _ 4 x 15 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 1 _ 15 rfl rfl) _ _
                                                                                                       (@Tropic.spot_intro q9 _ 5 _ 15 rfl rfl) rfl)) _ q18
                                                                                                     let q25 := q3.bar
                                                                                                     have q26 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q25 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                     have q27 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q25 q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                                                     have q28 := @Iff.mp (x ≤ q6) (Tropic.Good q9 true true q10) (@Tropic.Op.leSub q9 x _) (@And.left _ _ (@And.right _ _
                                                                                                       (@Params.fare_step_trigger q2 p x)))
                                                                                                     have q36 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q13 q12) (@Iff.refl _) e
                                                                                                     have q39 := Tropic.checked q9 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                                                                                                     have q41 := fun (q1 : ¬AlmostEq q4 x q6) => have q24 := (fun (q23 : ¬Tropic.Cmp q9 q4 q13 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :);
                                                                                                       have q30 := (fun (q22 : Tropic.Good q9 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q27
                                                                                                       (Tropic.Step.sign_zero _ _ q22 q28) :); have q32 := (fun (q7 : ¬Tropic.Promo q9 true q10 q12) =>
                                                                                                       have q20 := (Tropic.Lin.ofNotPromo q9 q14 q10 true q12 (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                       (Tropic.spot_intro q9 q14 0 q12 15 rfl rfl) q7 :); have q21 := (Tropic.Lin.plus q9 q14 true q10 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Lin.ofZero _ _ true q10 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 0))) q20 :); (Tropic.Lin.finish q9 q14 true q10 false (Tropic.Pack.spot (Nat.pow 15 2))
                                                                                                       (@Tropic.spot_intro q9 _ 2 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) q21 0 (@Tropic.checked q9 q14 _ 15 rfl rfl) q30 :) :);
                                                                                                       have q33 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q32) :); have q34 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                       (Classical.byContradiction q24) q27 :); have q35 := (Tropic.Step.cmp_link _ (Tropic.Step.two q9) _ _ q33 q34 :);
                                                                                                       have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q14 1 q13 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 2 q10 15 rfl rfl)
                                                                                                       (Classical.byContradiction q24) q27 (Tropic.Mag.rootMark q9 q4) :); have q38 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q9) _ _
                                                                                                       (Tropic.spot_intro q9 q14 2 q10 15 rfl rfl) _ _ (Tropic.spot_intro q9 q14 0 q12 15 rfl rfl) q33 q34 (Tropic.Mag.twoMark q9 q4) :);
                                                                                                       have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q14 0 q12 15 rfl rfl) _ _
                                                                                                       (Tropic.spot_intro q9 q14 1 q13 15 rfl rfl) q36 q35 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
                                                                                                     exact Classical.byContradiction q41))).2]
    intro _ y my
    obtain ⟨ym,yk⟩ := Sub.mem_inf.mp my
    rw [← u.cut hp hy hw yw] at ym
    obtain ⟨d,md,rfl⟩ := Hom.mem_image.mp ym
    apply g.mem_image_of_mem
    refine Sub.mem_inf.mpr ⟨md,?_⟩
    rw [Hom.mem_ker,← Hom.comp_apply,z.cut_comp hp hx hy hw (by (set_option backward.isDefEq.respectTransparency false in
                                                                 let q2 := z.toSettings
                                                                 let q3 := Scale.v q2.sharp
                                                                 let q4 := x + 1
                                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                 let q7 := Tropic.Step.one q6
                                                                 let q8 := x - q4
                                                                 let q9 := max q8 0
                                                                 let q10 := Tropic.Op.sub q6 q9 q8
                                                                 let q11 := Tropic.Step.zero q6
                                                                 have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 let q13 := Tropic.Op.inv q6 2
                                                                 let q14 : (Tropic.Basis q6) := { base := 21, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => x) fun h => q7) (Tropic.fork q6 2 (fun h => q4) fun h =>
                                                                                                    q8)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q10) fun h => q9) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q9 q11) (Tropic.fork q6 7
                                                                   (fun h => q11) fun h => q13))) }
                                                                 have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 x 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q4 21 rfl rfl)
                                                                   (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                                 have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q4 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 x 21 rfl rfl)
                                                                   (Tropic.Op.subRow q6 x q4)
                                                                 have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                 have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q9 21 rfl rfl)
                                                                   (Tropic.Op.subRow q6 q9 q8)
                                                                 have q19 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                 have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q14 8 q13 21 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 21 rfl rfl) _ _ q19
                                                                 have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 6 _ 21 rfl rfl) q11 _
                                                                   (@Tropic.spot_intro q6 q14 7 q11 21 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 5 q9 21 rfl rfl) (@Tropic.Op.subRow q6 q9 q11))) _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                                 have q22 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
                                                                 have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                 have q24 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q14 7 q11 21 rfl rfl) q23
                                                                 have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q22) (Tropic.Pack.spot (Nat.pow 21 7)) q24
                                                                 have q29 := fun (q27 : Tropic.Good q6 false false q13) => Tropic.Op.scalePos _ _ _ _ q19 (Tropic.Step.of_zero _ _ true q27)
                                                                 have q31 := Tropic.Lin.ofGood _ _ false q9 true _ _ (Tropic.spot_intro q6 q14 7 q11 21 rfl rfl) rfl
                                                                 let q37 := q2.bar
                                                                 have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q37 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                 have q39 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q37 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                                                 have q46 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q6 q14 6 _ 21 rfl rfl) (Tropic.Op.maxY q6 q8 q11)
                                                                 have q49 := fun (q1 : ¬AlmostLE q3 x q4) => have q36 := (fun (q35 : ¬Tropic.Cmp q6 q3 q7 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :);
                                                                   have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 :); have q42 := (fun (q30 : ¬Tropic.Good q6 false false q10) =>
                                                                   have q32 := (Tropic.Lin.ofGood _ _ false q9 true _ _ (@Tropic.spot_intro q6 q14 6 _ 21 rfl rfl) (Tropic.Op.maxComp q6 q8 q11 q30) :); have q33 := (Tropic.Lin.plus _ _ _ _
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
                                                                   (@Tropic.Lin.ofZero q6 q14 _ q9 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 6 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 7 q11 21 rfl rfl) q9 _
                                                                   (Tropic.spot_intro q6 q14 5 q9 21 rfl rfl) (@Tropic.Op.subRow q6 q9 q11))) _ q33 :); (Tropic.Lin.finish q6 q14 false q9 true (Tropic.Pack.spot (Nat.pow 21 5))
                                                                   (Tropic.spot_intro q6 q14 5 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 21 6))))) q34 0 (@Tropic.checked q6 q14 _ 21 rfl rfl) q40 :) :); have q44 := (fun (q26 : Tropic.Cmp q6 (Tropic.Step.two q6) q13 q10) =>
                                                                   Tropic.Step.cmp_link _ _ _ _ q26 q29 (Classical.byContradiction q42) :); have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                   (Tropic.spot_intro q6 q14 4 q10 21 rfl rfl) q44 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q45 (Tropic.Pack.spot
                                                                   (Nat.pow 21 6)) q46 :); (Tropic.Lin.finish q6 q14 true q13 true (Tropic.Pack.spot (Nat.pow 21 8)) (@Tropic.spot_intro _ _ 8 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                                                                                              (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                              (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 8)) 2)
                                                                                              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))))))) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q47) 1
                                                                                              (@Tropic.checked q6 q14 _ 21 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q19) :)
                                                                 exact Classical.byContradiction q49)) yw] at yk
    rw [Hom.mem_ker,Hom.comp_apply,yk,Hom.apply_zero]
  rw [Plates.heat, ← i.dim_image, ← Hom.image_comp]
  unfold v
  rw [← z.arc_shift_vy hp h₁ hy e ha b, Hom.image_comp]
  unfold f
  rw [Hom.image_comp, Hom.image_roll, Hom.image_roll (z.cut p w (x+1))]
  exact Sub.dim_mono (Hom.image_mono _ (Sub.roll_mono _ piece))

end Sync
end OAI.NumberTheory.RankCircuits.Square
