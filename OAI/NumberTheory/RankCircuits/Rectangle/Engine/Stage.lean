-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Dye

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
variable [PrismAPI] (z : Boat)

/-- Presentation of a hot object on the standard wire. -/
structure Stage where
  num : z.H.Zone z.w
  den : z.H.Zone z.w
  le : den ≤ num

namespace Stage
variable {z}

instance : Law z.Stage (z.H.zoneSpace.prod z.H.zoneSpace) :=
  Law.pull (fun X => (X.num,X.den))

instance : AllLegal z.Stage := ⟨fun X I => ⟨legal_all X.num I,legal_all X.den I⟩⟩

lemma legal_mk : Legal (mk (z := z)) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)), Plot (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G)
    (Chassis.H z.toChassis)) x → ∀ (x_1 : NSA.Obj.El ↑I → Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)), Plot (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G)
    (Chassis.H z.toChassis)) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), x_1 i ≤ x i), Plot (α := fun i => x_1 i ≤ x i) (S := trivialSpace Unit) x_2 → Plot (α := fun i => Stage z) (S := Space.prod (zoneSpace (G := z.G) (Chassis.H z.toChassis))
    (zoneSpace (G := z.G) (Chassis.H z.toChassis))) fun i => { num := x i, den := x_1 i, le := x_2 i } from fun I => plot_fun (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (β := fun i x => (den : Zone
    (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) → den ≤ x → Stage z) fun J r x a => plot_fun (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (β := fun i x_1 => x_1 ≤ x i → Stage z)
    fun J_1 r x_1 a => plot_fun (α := fun i => x_1 i ≤ x (ieval r i)) (β := fun i x => Stage z) fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j => Zone (G := z.G) (Chassis.H z.toChassis)
    (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G) (Chassis.H z.toChassis)) (x := fun (j : NSA.Obj.El ↑J_1) => x (ieval r j)) (Plot.reindex (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace
    (G := z.G) (Chassis.H z.toChassis)) (x := x) ‹Plot (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G) (Chassis.H z.toChassis)) x› r : Plot (α := fun j => Zone (G := z.G)
    (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G) (Chassis.H z.toChassis)) fun j => x (ieval r j)) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis)
    (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G) (Chassis.H z.toChassis)) (x := x_1) ‹Plot (α := fun i => Zone (G := z.G) (Chassis.H z.toChassis) (Chassis.w z.toChassis)) (S := zoneSpace (G := z.G)
    (Chassis.H z.toChassis)) x_1› r_1) x_2 ‹Plot (α := fun i => x_1 (ieval r_1 i) ≤ x (ieval r (ieval r_1 i))) (S := trivialSpace Unit) x_2›
  refine fun I x hx y hy l hl => (?_ : Plot (α := fun i => Stage z) (S := Space.prod (zoneSpace (G := z.G) (Chassis.H z.toChassis)) (zoneSpace (G := z.G) (Chassis.H z.toChassis))) fun i => { num := x i, den := y i, le := l i }); exact
    ⟨hx,hy⟩

lemma legal_num : Legal (num (z := z)) := legal_fun (fun _ _ h => h.1)
lemma legal_den : Legal (den (z := z)) := legal_fun (fun _ _ h => h.2)

@[reducible] def obj (X : z.Stage) : z.H.Obj := ⟨z.w,X.num,X.den,X.le⟩

abbrev Sub (X : z.Stage) := X.obj.Sub
abbrev El (X : z.Stage) := X.obj.El
abbrev view (X : z.Stage) {o} := X.obj.view (s := o)
abbrev dim (X : z.Stage) := X.obj.dim

lemma legal_obj : Legal (obj (z := z)) := by unfold obj; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_mk J) (legal_auto (Chassis.w z.toChassis) J)) (Plot.app (legal_num J) ‹Plot x›)) (Plot.app
                                               (legal_den J) ‹Plot x›)) (plot_proof fun i => (x i).le)

@[reducible] def sub (X : z.Stage) (U : X.Sub) : z.Stage :=
  ⟨U.zone,X.den,U.lo⟩
@[reducible] def quo (X : z.Stage) (U : X.Sub) : z.Stage :=
  ⟨X.num,U.zone,U.hi⟩

lemma legal_sub : Legal (sub (z := z)) := by unfold sub; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Stage z) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                               (x_1 : (j : NSA.Obj.El ↑J_1) → Sub (x (ieval r j))) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (legal_obj J_1)
                                               (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_1›)) (Plot.app (legal_den J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                               (legal_ieval_const r J_1) (plot_id J_1))))) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun [PrismAPI] {z : Boat} (X : Stage z) (U : Sub X) => U.lo) (x (ieval r i)) (x_1 i))
lemma legal_quo : Legal (quo (z := z)) := by unfold quo; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → Stage z) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J))
                                               (x_1 : (j : NSA.Obj.El ↑J_1) → Sub (x (ieval r j))) (a : Plot x_1) => Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (legal_num J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                               (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (legal_obj J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                               (plot_id J_1))))) ‹Plot x_1›)) (plot_proof fun (i : NSA.Obj.El ↑J_1) => (fun [PrismAPI] {z : Boat} (X : Stage z) (U : Sub X) => U.hi) (x (ieval r i)) (x_1 i))

end Stage

variable {z} [Fair z] {p : HPrime}

/-- The stage embeds into land interval [K,L]. -/
structure Fits (X : z.Stage) (K L : z.soil p) : Prop where
  hp : z.Has p
  low : z.sea ≤ K
  le : K ≤ L
  cover : L ≤ K ⊔ z.earth
  num : X.num ≤ z.hot L
  den : X.num ⊓ z.hot K = X.den

/-- The stage models the entire interval. -/
structure Model (X : z.Stage) (K L : z.soil p) : Prop extends Fits X K L where
  fills : X.num ⊔ z.hot K = z.hot L

variable (z)

/-- Canonical model -/
def theater (K L : z.soil p) : z.Stage :=
  ⟨z.hot L,z.hot L ⊓ z.hot K, inf_le_left⟩

lemma legal_theater : Legal (fun p => z.theater (p := p)) := by unfold theater; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → HPrime) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                                  (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → soil z.toParams (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1))
                                                                  (x_2 : (j : NSA.Obj.El ↑J_2) → soil z.toParams (x (ieval r (ieval r_1 j)))) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Stage.legal_mk J_2) (Plot.app (Plot.app
                                                                  (legal_hot z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app
                                                                  (Plot.app (Plot.app (Zone.legal_inf J_2) (legal_auto (Chassis.w z.toChassis) J_2)) (Plot.app (Plot.app (legal_hot z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                  (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app (legal_hot z J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
                                                                  (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                                  (plot_id J_2)))))) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun [PrismAPI] (z : Boat) {p : HPrime} (K L : soil z.toParams p) => inf_le_left) z (x_1 (ieval r_1 i)) (x_2 i))

variable {K L : z.soil p}

lemma theater_model (hp : z.Has p) (low : z.sea ≤ K) (le : K ≤ L) (cover : L ≤ K ⊔ z.earth) :
    Model (z.theater K L) K L where
  hp := hp
  low := low
  le := le
  cover := cover
  num := le_rfl
  den := rfl
  fills := sup_of_le_left (z.hot_mono hp low le)

variable {z} {X : z.Stage}

namespace Fits
variable (h : Fits X K L)
include h
lemma high : z.sea ≤ L := h.low.trans h.le

lemma master : X.num ≤ z.master p := h.num.trans (z.hot_le _)
lemma hue {o} {x : z.Bit o} (hx : x ∈ₕ X.num) : Hue (z.dyeHot p x) L :=
  z.dyeHot_member h.hp h.high (h.num hx)

lemma tint {o} {x y : z.Bit o} (hx : x ∈ₕ X.num) (hy : y ∈ₕ X.num) :
    Tint K (z.dyeHot p x) (z.dyeHot p y) ↔ X.view x hx = X.view y hy := by
  rw [z.dyeHot_tint h.hp h.low (h.master hx) (h.master hy), HX.Obj.view_eq]
  change _ ↔ x-y ∈ₕ X.den
  rw [← h.den,Zone.mem_inf,and_iff_right (X.num.sub_mem hx hy)]

lemma link : z.Link K L := link_ground h.low h.le h.cover

lemma amount : X.dim = (X.num ⊔ z.hot K).dim - (z.hot K).dim := by
  change X.num.dim - X.den.dim = _
  rw [← h.den]; linarith [Zone.dim_inf_add_sup X.num (z.hot K)]

lemma model (large : z.vol K L ≤ₐ[z.G.v] (X.dim / z.unit).val) : Model X K L := by
  refine ⟨h, Zone.eq_of_le_of_dim_ge (sup_le h.num (z.hot_mono h.hp h.low h.le)) ?_⟩
  rw [h.amount] at large
  apply sub_le_sub_iff_right (z.hot K).dim |>.mp
  apply (div_le_div_iff_of_pos_right z.unit_pos).mp
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toChassis
   let q3 := q2.toSettings
   let q4 := q3.G
   let q5 := Zone.dim (hot z L) - Zone.dim (hot z K)
   let q6 := Chassis.unit q2
   let q7 := q5 / q6
   let q8 := Zone.dim (X.num ⊔ hot z K) - Zone.dim (hot z K)
   let q9 := q8 / q6
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.R.val q5 / Scale.R.val q6
   let q14 := Scale.R.val q8 / Scale.R.val q6
   let q15 := Tropic.Op.sub q12 q13 q14
   let q16 := vol q2.toParams K L
   let q17 := q16 - Scale.R.val (q8 / q6)
   let q18 := max q17 0
   let q19 := Tropic.Step.one q12
   let q20 := Scale.R.val (q5 / q6) - q16
   let q21 : (Tropic.Basis q12) := { base := 17, env := Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q18) fun h => q19) (Tropic.fork q12 2 (fun h => q15) fun h => q14)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h =>
     q13) fun h => q20) (Tropic.fork q12 6 (fun h => q16) (Tropic.fork q12 7 (fun h => q17) fun h => Tropic.Op.sub q12 q18 q17))) }
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 2 q15 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q14 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q13 17 rfl rfl) (Tropic.Op.subRow q12 q13 q14)
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 5 q20 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 6 q16 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 4 q13 17 rfl rfl) (Tropic.Op.subRow q12 q13 q16)
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q21 7 q17 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 3 q14 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 6 q16 17 rfl rfl) (Tropic.Op.subRow q12 q16 q14)
   have q26 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q12 q21 _ (@Tropic.Lin.radd q12 q21 _ _ (@Tropic.spot_intro q12 q21 8 _ 17 rfl rfl) q17 _ (Tropic.spot_intro q12 q21 7 q17 17 rfl rfl) q18 _
     (@Tropic.spot_intro q12 q21 0 q18 17 rfl rfl) (@Tropic.Op.subRow q12 q18 q17)))
   have q27 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
   let q30 := Scale.R.val q7
   let q31 := Scale.R.val q9
   let q34 := Tropic.Step.two q12
   let q37 := Scale.v q4
   have q45 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q46 := q3.bar
   have q47 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.u) q46 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q48 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q46 q19 (And.left q45) (Tropic.Step.cmp_z _ _ _ _ q47)
   have q51 := @gap_hot qi1 _ qi2 _ (@hp qi1 _ _ _ _ _ h) _ _ (@low qi1 _ _ _ _ _ h) (@le qi1 _ _ _ _ _ h) (@cover qi1 _ _ _ _ _ h)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q12 q37 q19 q20) (@Iff.refl _) q51
   have q53 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q59 := Tropic.spot_intro q12 q21 8 (Tropic.Op.sub q12 q18 q17) 17 rfl rfl
   have q60 := Tropic.Lin.ofGood _ _ true q15 false _ _ q59 (Tropic.Op.maxX q12 q17 (Tropic.Step.zero q12))
   have q69 := @Iff.mp _ (¬Tropic.Cmp q12 q37 q19 q18) (@Iff.refl _) large
   have q71 := Tropic.checked q12 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q73 := fun (q1 : ¬q7 ≤ q9) => have q33 := (fun (q29 : Tropic.Good q12 false false q15) => have q32 := (@Iff.mpr (q30 ≤ q31) (Tropic.Good q12 true true q15) (Tropic.Op.leSub q12 q13 q14) (Tropic.Step.of_zero _ _ true q29) :); (q1
     (Iff.mpr (@RTrop.le q4 q7 q9) q32) :) :); have q41 := (fun (q38 : q30 = q31) => have q39 := (@Iff.mp (q30 = q31) (Tropic.Good q12 false false q15) (Tropic.Op.eqSub q12 q13 q14) q38 :); have q40 := (@Iff.mpr (q30 ≤ q31)
     (Tropic.Good q12 true true q15) (Tropic.Op.leSub q12 q13 q14) (Tropic.Step.of_zero _ _ true q39) :); (q1 (Iff.mpr (@RTrop.le q4 q7 q9) q40) :) :); have q42 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q7 q9) (Iff.mpr
     (@Iff.refl _) q41) :); have q44 := (fun (q36 : ¬Tropic.Cmp q12 q37 q19 q15) => @Iff.mp _ (¬¬Grow q37 1 (q30 - q31)) (@Iff.refl _) q42 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q21 1 q19 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 2 q15 17 rfl rfl) (Classical.byContradiction q44) q48 (Tropic.Mag.rootMark q12 q37) :); have q55 := (fun (q28 : Tropic.Promo q12 true q15 q20) =>
     have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q33 :); have q50 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q12 q21 2 q15 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 5 q20 17 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q28) q33 (Tropic.Mag.twoMark q12 q37) :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 5 q20 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q19 17 rfl rfl) q52 q35 _
     (Tropic.Mag.plus _ _ _ _ q49 _ q50) q53 :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofNotPromo q12 q21 q15 true q20 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q12 q21 5 q20 17 rfl rfl) q55 :);
     have q57 := (Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q56 :); have q65 := (fun (q63 : Tropic.Good q12 true true q15) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q7 q9) (@Iff.mpr _ _
     (Tropic.Op.leSub q12 q13 q14) q63)) :); have q67 := (fun (q10 : ¬Tropic.Promo q12 true q15 q18) => have q58 := (Tropic.Lin.ofNotPromo q12 q21 q15 true q18 (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.spot_intro q12 q21 0 q18 17 rfl rfl) q10 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q58 (Tropic.Pack.spot (Nat.pow 17 8)) q60 :); have q62 := (Tropic.Lin.plus q12 q21 true q15
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) q57 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 8))) q61 :);
     (Tropic.Lin.finish q12 q21 true q15 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q12 _ 2 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.spot (Nat.pow 17 8)))) q62 0 (@Tropic.checked q12 q21 _ 17 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q67) :); have q70 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q12 q21 2 q15 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 0 q18 17 rfl rfl) q68 q33 (Tropic.Mag.twoMark q12 q37) :);
     have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q21 0 q18 17 rfl rfl) _ _ (Tropic.spot_intro q12 q21 1 q19 17 rfl rfl) q69 (Tropic.Step.cmp_link _ q34 _ _ q68 q33) _ (Tropic.Mag.plus _ _ _ _ q49 _ q70) q71 :);
     (Tropic.Mag.finish _ _ q72 :)
   exact Classical.byContradiction q73)

end Fits

namespace Model
variable (h : Model X K L)
include h

abbrev fits : Fits X K L := h.toFits

lemma size : (X.dim / z.unit).val =ₐ[z.G.v] z.vol K L := by
  rw [h.amount,h.fills]; exact z.gap_hot h.hp h.low h.le h.cover

lemma lift {o} {x : z.Bit o} (hx : x ∈ₕ z.hot L) :
    ∃ y, y ∈ₕ X.num ∧ Tint K (z.dyeHot p x) (z.dyeHot p y) := by
  obtain ⟨y,hy,u,hu,eq⟩ := Zone.mem_sup.mp (h.fills ▸ hx : x ∈ₕ X.num ⊔ z.hot K)
  exact ⟨y,hy,(z.dyeHot_tint h.hp h.low (z.hot_le _ hx) (h.master hy)).mpr
    (by rwa [← eq,add_sub_cancel_left])⟩

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square
