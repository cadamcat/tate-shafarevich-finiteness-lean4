-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

/-- Subobject recognizes land N. -/
def Marks (X : z.Stage) (U : X.Sub) (N : z.soil p) :=
  ∀ ⦃o⦄ ⦃x : z.Bit o⦄ (hx : x ∈ₕ X.num), X.view x hx ∈ₕ U ↔ Hue (z.dyeHot p x) N

variable {U V : X.Sub}

namespace Marks
variable (h : Marks X U N)
include h

lemma zone (hx : x ∈ₕ X.num) : x ∈ₕ U.zone ↔ Hue (z.dyeHot p x) N :=
  Sub.view_mem.symm.trans (h hx)

lemma le (k : Marks X V M) (l : N ≤ M) : U ≤ V := by
  rintro _ _ ⟨x,hx,rfl⟩
  exact (k _).mpr (((h.zone (U.hi hx)).mp hx).mono l)

lemma eq (k : Marks X V N) : U = V := le_antisymm (h.le k le_rfl) (k.le h le_rfl)

lemma inf (k : Marks X V M) : Marks X (U ⊓ V) (N ⊓ M) := by
  intro _ x hx; rw [Sub.mem_inf,h hx,k hx,hue_inf]

end Marks

/-- Subobject realizing intermediate N. -/
def tile (X : z.Stage) (N : z.soil p) : X.Sub :=
  ⟨(X.num ⊓ z.hot N) ⊔ X.den,le_sup_right,sup_le inf_le_left X.le⟩

lemma legal_tile : Legal (fun q W (N : z.soil q) => tile W N) := by unfold tile; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
                                                                      (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J_2) (Plot.app (Stage.legal_obj J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                         (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) (Plot.app (legal_wire J_2) (Plot.app (Stage.legal_obj J_2) (Plot.app
                                                                         (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Plot.app (Plot.app (Zone.legal_inf J_2) (Plot.app (legal_wire J_2)
                                                                         (Plot.app (Stage.legal_obj J_2) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (Plot.app (Stage.legal_num J_2)
                                                                         (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) (Plot.app (Plot.app (legal_hot z J_2) (Plot.app (Plot.asLegal a J_2)
                                                                         (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) a_2 :) :) :) (Plot.app (Stage.legal_den J_2) (Plot.app
                                                                         (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :) (plot_proof fun i => tile._proof_1 (x_1 (ieval r_1 i)) (x_2 i)) :)
                                                                         (plot_proof fun i => tile._proof_2 (x_1 (ieval r_1 i)) (x_2 i)) :)

namespace Fits
variable (h : Fits X K L)
include h

lemma tile_zone (l : K ≤ N) : (tile X N).zone = X.num ⊓ z.hot N :=
  sup_of_le_left (by
    rw [← h.den]; exact inf_le_inf_left _ (z.hot_mono h.hp h.low l))

lemma marks (l : K ≤ N) : Marks X (tile X N) N := by
  intro _ x hx
  rw [Sub.view_mem,h.tile_zone l,Zone.mem_inf,and_iff_right hx]
  exact z.dyeHot_truth h.hp (h.low.trans l) (h.master hx)

lemma marks_top : Marks X ⊤ L := fun _ _ hx => iff_of_true Sub.mem_top (h.hue hx)
lemma marks_bot : Marks X ⊥ K := by
  rw [show (⊥ : X.Sub) = tile X K by
    rw [← Sub.zone_inj,h.tile_zone le_rfl,h.den]; rfl]
  exact h.marks le_rfl

lemma mark_zone (m : Marks X U N) (l : K ≤ N) :
    U.zone = X.num ⊓ z.hot N := by
  rw [m.eq (h.marks l),h.tile_zone l]

lemma sub (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Fits (X.sub U) K N where
  hp := h.hp
  low := h.low
  le := l
  cover := r.trans h.cover
  num := (h.mark_zone m l).le.trans inf_le_right
  den := by
    change U.zone ⊓ _ = _
    rw [h.mark_zone m l,inf_assoc,inf_of_le_right (z.hot_mono h.hp h.low l)]
    exact h.den

lemma quo (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Fits (X.quo U) N L where
  hp := h.hp
  low := h.low.trans l
  le := r
  cover := h.cover.trans (sup_le_sup_right l _)
  num := h.num
  den := (h.mark_zone m l).symm

end Fits

namespace Model
variable (h : Model X K L)
include h

lemma sub (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Model (X.sub U) K N := by
  refine ⟨h.fits.sub m l r, ?_⟩
  change U.zone ⊔ _ = _
  rw [h.mark_zone m l, sup_comm,
    ← sup_inf_assoc_of_le _ (z.hot_mono h.hp h.low l),
    sup_comm, h.fills, inf_of_le_right (z.hot_mono h.hp (h.low.trans l) r)]

lemma quo (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Model (X.quo U) N L := by
  refine ⟨h.fits.quo m l r, ?_⟩
  exact le_antisymm (sup_le h.num (z.hot_mono h.hp (h.low.trans l) r))
    (h.fills.ge.trans (sup_le_sup_left (z.hot_mono h.hp h.low l) _))

lemma dim (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) :
    (U.dim / z.unit).val =ₐ[z.G.v] z.vol K N := (h.sub m l r).size

lemma leak (m : Marks X U N) (l : K ≤ N) (r : N ≤ L)
    (k : Marks X V M) (a : K ≤ M) :
    ((U.leak V) / z.unit).val =ₐ[z.G.v] z.vol M N := by
  have t := h.dim m l r
  have d := h.dim (k.inf m) (le_inf a l) (inf_le_right.trans r)
  rw [← z.vol_add (h.sub m l r).link (le_inf a l) inf_le_right,z.vol_inf] at t
  rw [Sub.leak,inf_comm,sub_div]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := Chassis.unit z.toChassis
   let q6 := Sub.dim U / q5
   let q7 := Sub.dim (V ⊓ U) / q5
   let q8 := Scale.R.val (q6 - q7)
   let q9 := vol q2 M N
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.two q12
   let q14 := q8 - q9
   let q15 := Scale.R.val (Sub.dim (V ⊓ U) / q5) - vol q2 K (M ⊓ N)
   let q16 := Tropic.Step.one q12
   let q17 := Scale.R.val q6
   let q18 := Scale.R.val (Sub.dim (V ⊓ U)) / Scale.R.val q5
   let q19 := Scale.R.val (Sub.dim U) / Scale.R.val q5
   let q20 := q17 - (vol q2 K (M ⊓ N) + q9)
   let q21 : (Tropic.Basis q12) := { base := 19, env := Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15) fun h => q16) (Tropic.fork q12 2 (fun h => q14) (Tropic.fork q12 3 (fun h => q17 - Scale.R.val q7) fun h =>
                                       q18))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => q19) fun h => q9) (Tropic.fork q12 7 (fun h => vol q2 K (M ⊓ N)) (Tropic.fork q12 8 (fun h => vol q2 K (M ⊓ N) + q9) fun h => q20))) }
   have q22 := Tropic.spot_intro q12 q21 3 (q17 - Scale.R.val q7) 19 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q12 q21 4 q18 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 5 q19 19 rfl rfl) (Tropic.Op.subRow q12 q19 q18)
   have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q21 q14 _ (@Tropic.spot_intro q12 q21 2 q14 19 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 6 q9 19 rfl rfl) _ _ q22 (@Tropic.Op.subRow q12 _ q9))
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q21 q20 _ (@Tropic.spot_intro q12 q21 9 q20 19 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 19 rfl rfl) q19 _ (Tropic.spot_intro q12 q21 5 q19 19 rfl rfl)
     (@Tropic.Op.subRow q12 q19 _)) _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 q15 _ (@Tropic.spot_intro q12 q21 0 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 7 _ 19 rfl rfl) q18 _
     (Tropic.spot_intro q12 q21 4 q18 19 rfl rfl) (@Tropic.Op.subRow q12 q18 _)))
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 7 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q12 q21 6 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q12 q21 8 _ 19 rfl rfl) rfl) _ q26
   have q28 := Tropic.Lin.ofZero _ _ false q14 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q27)
   have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q33 := q3.bar
   have q34 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q33 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q35 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q33 q16 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q34)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q16 q20) (@Iff.refl _) t
   have q40 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q49 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q16 q15) (@Iff.refl _) d
   have q51 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q53 := fun (q1 : ¬AlmostEq q4 q8 q9) => have q31 := (fun (q30 : ¬Tropic.Cmp q12 q4 q16 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q35 :);
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 1 q16 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q14 19 rfl rfl) (Classical.byContradiction q31) q35 (Tropic.Mag.rootMark q12 q4) :); have q42 := (fun
     (q29 : Tropic.Cmp q12 q13 q14 q20) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 9 q20 19 rfl rfl) q29 q36 (Tropic.Mag.twoMark q12 q4) :);
     have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 9 q20 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q16 19 rfl rfl) q37 (Tropic.Step.cmp_link _ _ _ _ q29 q36) _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) q40 :);
     (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall q12 q21 false q14 true q20 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q12 q21 9 q20 19 rfl rfl) q42 :); have q47 := (fun (q10 : ¬Tropic.Cmp q12 q13 q14 q15) =>
     have q44 := (Tropic.Lin.ofSmall q12 q21 false q14 false q15 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q12 q21 0 q15 19 rfl rfl) q10 :); have q45 := (Tropic.Lin.plus q12 q21 false q14 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 9))) q43 (Tropic.Pack.spot (Nat.pow 19 0)) q44 :); (Tropic.Lin.finish q12 q21 false q14 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q12 _ 2 q14 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q45) 0 (@Tropic.checked q12 q21 _ 19 rfl rfl) q36 :) :); have q48 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q47) q36 :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q21 2 q14 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q15 19 rfl rfl) (Classical.byContradiction q47) q36
     (Tropic.Mag.twoMark q12 q4) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q15 19 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q16 19 rfl rfl) q49 q48 _ (Tropic.Mag.plus _ _ _ _ q38 _ q50) q51 :);
     (Tropic.Mag.finish _ _ q52 :)
   exact Classical.byContradiction q53)

lemma mark_if (l : K ≤ N) (r : N ≤ L)
    (incl : U ≤ tile X N) (large : z.vol K N ≤ₐ[z.G.v] (U.dim / z.unit).val) :
    Marks X U N := by
  rw [Sub.eq_of_le_of_dim_ge incl (by apply (div_le_div_iff_of_pos_right z.unit_pos).mp; (set_option backward.isDefEq.respectTransparency false in
                                                                                          rename_i qi1 qi2
                                                                                          let q2 := z.toChassis
                                                                                          let q3 := q2.toSettings
                                                                                          let q4 := q3.G
                                                                                          let q5 := Chassis.unit q2
                                                                                          let q6 := Sub.dim (tile X N) / q5
                                                                                          let q7 := Sub.dim U / q5
                                                                                          have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                          let q11 := Scale.R.val (Sub.dim (tile X N)) / Scale.R.val q5
                                                                                          let q12 := Scale.R.val (Sub.dim U) / Scale.R.val q5
                                                                                          let q13 := Tropic.Op.sub q10 q11 q12
                                                                                          let q14 := vol q2.toParams K N
                                                                                          let q15 := q14 - Scale.R.val (Sub.dim U / q5)
                                                                                          let q16 := max q15 0
                                                                                          let q17 := Tropic.Step.one q10
                                                                                          let q18 := Scale.R.val (Sub.dim (tile X N) / q5) - q14
                                                                                          let q19 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q16) fun h => q17)
                                                                                                                              (Tropic.fork q10 2 (fun h => q13) fun h => q12)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q11) fun h =>
                                                                                            q18) (Tropic.fork q10 6 (fun h => q14) (Tropic.fork q10 7 (fun h => q15) fun h => Tropic.Op.sub q10 q16 q15))) }
                                                                                          have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 2 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q12 17 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q10 q19 4 q11 17 rfl rfl) (Tropic.Op.subRow q10 q11 q12)
                                                                                          have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 5 q18 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 6 q14 17 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q10 q19 4 q11 17 rfl rfl) (Tropic.Op.subRow q10 q11 q14)
                                                                                          have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                                                          have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q19 7 q15 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 3 q12 17 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q10 q19 6 q14 17 rfl rfl) (Tropic.Op.subRow q10 q14 q12)
                                                                                          have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q10 q19 _ (@Tropic.Lin.radd q10 q19 _ _ (@Tropic.spot_intro q10 q19 8 _ 17 rfl rfl) q15 _
                                                                                            (Tropic.spot_intro q10 q19 7 q15 17 rfl rfl) q16 _ (@Tropic.spot_intro q10 q19 0 q16 17 rfl rfl) (@Tropic.Op.subRow q10 q16 q15)))
                                                                                          have q25 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
                                                                                          have q27 := @Fits.marks qi1 _ qi2 _ _ _ _ _ (@toFits qi1 _ _ _ _ _ h) l
                                                                                          let q28 := Scale.v q4
                                                                                          have q29 := @Iff.mp _ (¬Tropic.Cmp q10 q28 q17 q18) (@Iff.refl _) (@dim qi1 _ qi2 _ _ _ _ _ _ h q27 l r)
                                                                                          let q31 := Scale.R.val q6
                                                                                          let q32 := Scale.R.val q7
                                                                                          let q35 := Tropic.Step.two q10
                                                                                          have q45 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                          let q46 := q3.bar
                                                                                          have q47 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q46 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                          have q48 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q46 q17 (And.left q45) (Tropic.Step.cmp_z _ _ _ _ q47)
                                                                                          have q56 := Tropic.spot_intro q10 q19 8 (Tropic.Op.sub q10 q16 q15) 17 rfl rfl
                                                                                          have q57 := Tropic.Lin.ofGood _ _ true q13 false _ _ q56 (Tropic.Op.maxX q10 q15 (Tropic.Step.zero q10))
                                                                                          have q66 := @Iff.mp _ (¬Tropic.Cmp q10 q28 q17 q16) (@Iff.refl _) large
                                                                                          have q68 := Tropic.checked q10 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
                                                                                          have q70 := fun (q1 : ¬q6 ≤ q7) => have q34 := (fun (q30 : Tropic.Good q10 false false q13) => have q33 := (@Iff.mpr (q31 ≤ q32)
                                                                                            (Tropic.Good q10 true true q13) (Tropic.Op.leSub q10 q11 q12) (Tropic.Step.of_zero _ _ true q30) :); (q1 (Iff.mpr (@RTrop.le q4 q6 q7) q33) :) :);
                                                                                            have q41 := (fun (q38 : q31 = q32) => have q39 := (@Iff.mp (q31 = q32) (Tropic.Good q10 false false q13) (Tropic.Op.eqSub q10 q11 q12) q38 :);
                                                                                            have q40 := (@Iff.mpr (q31 ≤ q32) (Tropic.Good q10 true true q13) (Tropic.Op.leSub q10 q11 q12) (Tropic.Step.of_zero _ _ true q39) :); (q1 (Iff.mpr
                                                                                            (@RTrop.le q4 q6 q7) q40) :) :); have q42 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q6 q7) (Iff.mpr (@Iff.refl _) q41) :); have q44 := (fun
                                                                                            (q37 : ¬Tropic.Cmp q10 q28 q17 q13) => @Iff.mp _ (¬¬Grow q28 1 (q31 - q32)) (@Iff.refl _) q42 (@Iff.mpr _ _ (@Iff.refl _) q37) :);
                                                                                            have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q19 1 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 2 q13 17 rfl rfl)
                                                                                            (Classical.byContradiction q44) q48 (Tropic.Mag.rootMark q10 q28) :); have q52 := (fun (q26 : Tropic.Promo q10 true q13 q18) =>
                                                                                            have q36 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q26) q34 :); have q50 := (Tropic.Mag.weak _ _ _ q35 _ _
                                                                                            (Tropic.spot_intro q10 q19 2 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 5 q18 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26) q34
                                                                                            (Tropic.Mag.twoMark q10 q28) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 5 q18 17 rfl rfl) _ _
                                                                                            (Tropic.spot_intro q10 q19 1 q17 17 rfl rfl) q29 q36 _ (Tropic.Mag.plus _ _ _ _ q49 _ q50) (@Tropic.checked q10 q19 _ 17 rfl rfl) :);
                                                                                            (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofNotPromo q10 q19 q13 true q18 (Tropic.Pack.spot (Nat.pow 17 5))
                                                                                            (Tropic.spot_intro q10 q19 5 q18 17 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 5))) q53 :); have q62 := (fun (q60 : Tropic.Good q10 true true q13) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q6 q7) (@Iff.mpr _ _
                                                                                            (Tropic.Op.leSub q10 q11 q12) q60)) :); have q64 := (fun (q8 : ¬Tropic.Promo q10 true q13 q16) =>
                                                                                            have q55 := (Tropic.Lin.ofNotPromo q10 q19 q13 true q16 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q10 q19 0 q16 17 rfl rfl) q8 :);
                                                                                            have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q55 (Tropic.Pack.spot (Nat.pow 17 8)) q57 :);
                                                                                            have q59 := (Tropic.Lin.plus q10 q19 true q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
                                                                                            (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 5)))) q54 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 8))) q58 :);
                                                                                            (Tropic.Lin.finish q10 q19 true q13 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q10 _ 2 q13 17 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                                                                            (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 8)))) q59 0 (@Tropic.checked q10 q19 _ 17 rfl rfl) q62 :) :);
                                                                                            have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q67 := (Tropic.Mag.weak _ _ _ q35 _ _
                                                                                            (Tropic.spot_intro q10 q19 2 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 0 q16 17 rfl rfl) q65 q34 (Tropic.Mag.twoMark q10 q28) :);
                                                                                            have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q19 0 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q19 1 q17 17 rfl rfl) q66
                                                                                            (Tropic.Step.cmp_link _ q35 _ _ q65 q34) _ (Tropic.Mag.plus _ _ _ _ q49 _ q67) q68 :); (Tropic.Mag.finish _ _ q69 :)
                                                                                          exact Classical.byContradiction q70))]
  exact h.marks l

lemma sup (m : Marks X U N) (l : K ≤ N) (r : N ≤ L)
    (k : Marks X V M) (a : K ≤ M) (b : M ≤ L) :
    Marks X (U ⊔ V) (N ⊔ M) := by
  have c := l.trans (le_sup_left (b := M))
  refine h.mark_if c (sup_le r b)
    (sup_le (m.le (h.marks c) le_sup_left) (k.le (h.marks c) le_sup_right)) ?_
  have e := h.leak m l r k a
  rw [U.leak_eq,sub_div] at e
  rw [← z.vol_add (link_ground h.low c ((sup_le r b).trans h.cover)) a le_sup_right,
    sup_comm N, z.vol_sup]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.G
   let q5 := vol q2 K M
   let q6 := vol q2 M N
   let q7 := q5 + q6
   let q8 := Chassis.unit z.toChassis
   let q9 := Scale.R.val (Sub.dim (U ⊔ V) / q8)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.two q12
   let q14 := q7 - q9
   let q15 := max q14 0
   let q16 := Sub.dim V / q8
   let q17 := Scale.R.val (Sub.dim (U ⊔ V) / q8 - q16) - q6
   let q18 := Tropic.Step.one q12
   let q19 := Scale.R.val (Sub.dim (U ⊔ V)) / Scale.R.val q8
   let q20 := Tropic.Op.sub q12 q15 q14
   let q21 := Tropic.Step.zero q12
   let q22 : (Tropic.Basis q12) := { base := 23, env := Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q17) (Tropic.fork q12 1 (fun h => q18) fun h => q15)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q5) fun h => q6)
                                       (Tropic.fork q12 5 (fun h => q7) fun h => q14))) (Tropic.fork q12 9 (Tropic.fork q12 7 (fun h => q19) (Tropic.fork q12 8 (fun h => q20) fun h => Scale.R.val (Sub.dim (U ⊔ V) / q8) - Scale.R.val q16))
     (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => Scale.R.val (Sub.dim V) / Scale.R.val q8) fun h => Scale.R.val q16 - q5) (Tropic.fork q12 12 (fun h => Tropic.Op.sub q12 q15 q21) fun h => q21))) }
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q22 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 7 q19 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 5 q7 23 rfl rfl) (Tropic.Op.subRow q12 q7 q19)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q22 8 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 6 q14 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) (Tropic.Op.subRow q12 q15 q14)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 _ q5 _ (@Tropic.spot_intro q12 _ 3 q5 23 rfl rfl) q6 _ (@Tropic.spot_intro q12 _ 4 q6 23 rfl rfl) q7 _ (@Tropic.spot_intro q12 _ 5 q7 23 rfl rfl) rfl) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q22 _ (@Tropic.Lin.radd q12 q22 q17 _ (@Tropic.spot_intro q12 q22 0 q17 23 rfl rfl) q6 _ (@Tropic.spot_intro q12 q22 4 q6 23 rfl rfl) _ _
     (@Tropic.spot_intro q12 q22 9 _ 23 rfl rfl) (@Tropic.Op.subRow q12 _ q6))) _ (@Tropic.Lin.rzNeg q12 q22 _ (@Tropic.Lin.radd q12 q22 _ _ (@Tropic.spot_intro q12 q22 11 _ 23 rfl rfl) q5 _ (@Tropic.spot_intro q12 q22 3 q5 23 rfl rfl) _ _
     (@Tropic.spot_intro q12 q22 10 _ 23 rfl rfl) (@Tropic.Op.subRow q12 _ q5)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q22 _ (@Tropic.Lin.radd q12 q22 _ _ (@Tropic.spot_intro q12 q22 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q22 10 _ 23 rfl rfl) q19 _
     (Tropic.spot_intro q12 q22 7 q19 23 rfl rfl) (@Tropic.Op.subRow q12 q19 _))) _ q27
   have q29 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28)
   have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q34 := q3.bar
   have q35 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q34 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q36 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q34 q18 (And.left q33) (Tropic.Step.cmp_z _ _ _ _ q35)
   have q39 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q12 q22 13 q21 23 rfl rfl) rfl
   have q58 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q18 q17) (@Iff.refl _) e
   have q61 := Tropic.checked q12 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q63 := fun (q1 : ¬AlmostLE q4 q7 q9) => have q32 := (fun (q31 : ¬Tropic.Cmp q12 q4 q18 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q36 :);
     have q44 := (fun (q38 : ¬Tropic.Good q12 false false q20) => have q40 := (Tropic.Lin.ofGood _ _ false q15 true _ _ (@Tropic.spot_intro q12 q22 12 _ 23 rfl rfl) (Tropic.Op.maxComp q12 q14 q21 q38) :);
     have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q22 _ q15 _
     (@Tropic.Lin.radd q12 q22 _ _ (@Tropic.spot_intro q12 q22 12 _ 23 rfl rfl) q21 _ (@Tropic.spot_intro q12 q22 13 q21 23 rfl rfl) q15 _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) (@Tropic.Op.subRow q12 q15 q21))) _ q41 :);
     (Tropic.Lin.finish q12 q22 false q15 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
     (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) q42 0
     (@Tropic.checked q12 q22 _ 23 rfl rfl) q37 :) :); have q46 := (fun (q30 : Tropic.Cmp q12 q13 q15 q20) => Tropic.Step.cmp_link _ _ _ _ q30 q37 (Classical.byContradiction q44) :); have q47 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q12 q22 8 q20 23 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q47 :); have q52 := (fun (q50 : Tropic.Cmp q12 q13 q15 (Scale.R.val q16 - q5)) =>
     have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q22 11 _ 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 1 q18 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@dim qi1 z qi2 p X K L M V h k a b))
     (@Tropic.Step.cmp_link q12 q13 q15 _ q50 q37) _ (@Tropic.Mag.plus q12 q22 q4 _ (@Tropic.Mag.weak q12 q22 q4 q4 q18 _ (Tropic.spot_intro q12 q22 1 q18 23 rfl rfl) q15 _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl)
     (Classical.byContradiction q32) q36 (@Tropic.Mag.rootMark q12 q4)) _ (@Tropic.Mag.weak q12 q22 q4 q13 q15 _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q22 11 _ 23 rfl rfl) q50 q37
     (@Tropic.Mag.twoMark q12 q4))) (@Tropic.checked q12 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q12 q22 11 _ 23 rfl rfl) q52 :); have q56 := (fun
     (q10 : ¬Tropic.Cmp q12 q13 q15 q17) => have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q22 0 q17 23 rfl rfl) q10 :); have q54 := (Tropic.Lin.plus q12 q22 false q15 (Tropic.Pack.spot (Nat.pow 23 0)) q49
     (Tropic.Pack.spot (Nat.pow 23 11)) q53 :); (Tropic.Lin.finish q12 q22 false q15 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q12 _ 2 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q12 q22 _ 23 rfl rfl) q37 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q56) q37 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q22 1 q18 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) (Classical.byContradiction q32) q36
     (Tropic.Mag.rootMark q12 q4) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q22 2 q15 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 0 q17 23 rfl rfl) (Classical.byContradiction q56) q37 (Tropic.Mag.twoMark q12 q4) :);
     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q22 0 q17 23 rfl rfl) _ _ (Tropic.spot_intro q12 q22 1 q18 23 rfl rfl) q58 q57 _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
   exact Classical.byContradiction q63)

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square
