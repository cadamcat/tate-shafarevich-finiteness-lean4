-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Boat
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post
public import OAI.NumberTheory.EllipticRank.Rebase.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Filter Params
variable [PrismAPI]

class Fair (z : Boat) : Prop extends
    SectionPage z.toPlates, ColdPage z.toPlates, PlusPage z.toPlates where

  sharp_eq : z.sharp = z.G
  space : z.roomy = true
  unit_pos : 0 < z.unit

  dim_strip {x} : z.Strip x → (z.v x).dim = z.unit * z.G.res x

  under {x} : z.Strip x → ∀ {p}, z.red₂ p (z.v x) ≤ z.master p

  hot_le {p} (X : z.soil p) : z.hot X ≤ z.master p
  hotPair_le {p} (X : z.ground p) :
    z.hotPair X ≤ (z.master p).prod (z.master p)

  dim_hot {p} : z.Has p → ∀ {X : z.soil p}, z.sea ≤ X →
    ((z.hot X).dim / z.unit).val =ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth)
  dim_hotPair {p} : z.Has p → ∀ {X : z.ground p}, z.sea ≤ X →
    ((z.hotPair X).dim / z.unit).val =ₐ[z.G.v] z.vol z.sea (X ⊓ z.earth)

  hot_sea {p} : z.Has p → z.hot (p := p) z.sea = ⊥
  hot_earth {p} : z.Has p → z.hot (p := p) z.earth = z.master p

  color_iff {p o} {x : z.Bit o} : z.Has p → ∀ {X : z.soil p}, z.sea ≤ X →
    x ∈ₕ z.master p →
    (x ∈ₕ z.hot X ↔ ∀ᶠ ω in z.germ p o, ω.color x ∈ₗ X)

  pair_color_iff {p o} {x y : z.Bit o} : z.Has p → ∀ {X : z.ground p}, z.sea ≤ X →
    x ∈ₕ z.master p → y ∈ₕ z.master p →
    (x.pair y ∈ₕ z.hotPair X ↔
      ∀ᶠ ω in z.germ p o, z.zip (ω.color x) (ω.color y) ∈ₗ X)

  color_add {p o} {x y : z.Bit o} : z.Has p →
    x ∈ₕ z.master p → y ∈ₕ z.master p →
    ∀ᶠ ω in z.germ p o, ω.color (x+y) - (ω.color x + ω.color y) ∈ₗ z.sea

  hot_roll {p o} {x : z.Bit o} {d : z.Pulse p} {t} :
    z.Has p → z.Plays d t → ∀ {X : z.soil p},
    z.sea ≤ X → x ∈ₕ z.master p →
    (x.roll t ∈ₕ z.hot X ↔ x ∈ₕ z.hot ((z.time d).pull X))

  clears {p x} {j : ℕˢ} :
    z.Has p → z.Strip x → j ≤ z.countMaster p → x ≤ₐ[z.G.v] z.fare p j →
    z.red₂ p (z.v x) ⊓ z.hot (p := p) (z.crates j) = ⊥

  color_track {p x y A o} {i : z.Bit o} :
    z.Has p → z.Pass x y A →
    i ∈ₕ z.master p → z.H.act (z.track A) i ∈ₕ z.master p →
    ∀ᶠ ω in z.germ p o, (z.nib A).hit (ω.color i) -
      ω.color (z.H.act (z.track A) i) ∈ₗ z.sea

  color_prune {p o} {U : z.H.Zone z.w} {i : z.Bit o} :
    z.Has p → U ≤ z.master p → i ∈ₕ U →
    ∀ f : IPred (z.k.fin p), ∃ j, j ∈ₕ U ∧
      ∀ᶠ ω in z.germ p o, (z.prune (z.placeFlag f)).hit (ω.color i) - ω.color j ∈ₗ z.sea

  monochrome {p s x} :
    z.Has p → (z.Live s ∨ z.Extra s) → z.Width x →
    z.red₂ p (z.ev s x).ker.zone ≤ z.hot (p := p) (z.ghost s ⊔ z.sea)

  duplex {p s x y A o} {i j : z.Bit o} :
    z.Has p → z.Live s → z.Width x → z.Width y → z.CheapB A →
    i.pair j ∈ₕ z.red₂ p (z.MM s x y A) →
    ∀ {r : z.Pen p} {e}, z.Note s r (z.atPrime p A) →
      ((z.stroke e).pen * r).Sends (z.plain s) (z.plain s) →
      ∀ᶠ ω in z.germ p o, r.hit (ω.color i) - ω.color j ∈ₗ
        (z.stroke e).pen.pull (z.stroke 8 ◃ z.plain s)

namespace Boat
export Fair (sharp_eq space unit_pos dim_strip under hot_le hotPair_le dim_hot dim_hotPair
  hot_sea hot_earth color_iff pair_color_iff color_add hot_roll clears color_track color_prune
  monochrome duplex)

variable (z : Boat) [Fair z]
example : SectionPage z.toPlates := inferInstance
example : z.roomy = true := z.space

variable {p : HPrime}

lemma color_zero {o} (hp : z.Has p) :
    ∀ᶠ ω in z.germ p o, ω.color 0 ∈ₗ z.sea :=
  (z.color_iff hp le_rfl (Zone.zero_mem _)).mp (Zone.zero_mem _)

lemma color_sub {o} {x y : z.Bit o} (hp : z.Has p)
    (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    ∀ᶠ ω in z.germ p o, ω.color (x-y) - (ω.color x - ω.color y) ∈ₗ z.sea := by
  filter_upwards [z.color_add hp (Zone.sub_mem _ m n) n] with ω h
  rw [sub_add_cancel] at h
  rw [sub_sub_eq_add_sub]
  simpa using z.sea.holds_zero.sub h

lemma hot_mono (hp : z.Has p) {X Y : z.soil p} (h : z.sea ≤ X) (l : X ≤ Y) :
    z.hot X ≤ z.hot Y := by
  intro _ x hx
  have m := z.hot_le _ hx
  exact (z.color_iff hp (h.trans l) m).mpr
    (((z.color_iff hp h m).mp hx).mono (fun _ hm => hm.mono l))

lemma hot_inf (hp : z.Has p) {X Y : z.soil p} (h : z.sea ≤ X) (k : z.sea ≤ Y) :
    z.hot (X ⊓ Y) = z.hot X ⊓ z.hot Y := by
  have l := le_inf h k
  refine le_antisymm (le_inf (z.hot_mono hp l inf_le_left) (z.hot_mono hp l inf_le_right)) ?_
  intro _ x hx
  rw [Zone.mem_inf] at hx
  have m := z.hot_le _ hx.1
  simpa [z.color_iff hp l m,z.color_iff hp h m,z.color_iff hp k m,eventually_and] using hx

lemma gap_hot (hp : z.Has p) {X Y : z.soil p}
    (h : z.sea ≤ X) (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) :
    (((z.hot Y).dim - (z.hot X).dim)/z.unit).val =ₐ[z.G.v] z.vol X Y := by
  rw [sub_div]
  have t := z.dim_hot hp (h.trans l)
  rw [← z.vol_add (link_ground le_rfl (le_inf (h.trans l) Land.sea_earth)
      (inf_le_right.trans le_sup_right)) (le_inf h Land.sea_earth) (inf_le_inf_right _ l),
      vol_trim l k] at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toChassis
   let q3 := q2.toParams
   let q4 := q3.toSettings
   let q5 := Scale.v q4.G
   let q6 := Chassis.unit q2
   let q7 := Zone.dim (hot z Y) / q6
   let q8 := Zone.dim (hot z X) / q6
   let q9 := Scale.R.val (q7 - q8)
   let q10 := vol q3 X Y
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Step.two q13
   let q15 := q9 - q10
   let q16 := Scale.R.val q8
   let q17 : (Land q3 p q4.L) := sea q3
   let q18 : (Land q3 p q4.L) := earth q3
   let q19 := q16 - vol q3 q17 (X ⊓ q18)
   let q20 := Tropic.Step.one q13
   let q21 := Scale.R.val q7
   let q22 := Scale.R.val (Zone.dim (hot z X)) / Scale.R.val q6
   let q23 := Scale.R.val (Zone.dim (hot z Y)) / Scale.R.val q6
   let q24 := q21 - (vol q3 q17 (X ⊓ q18) + q10)
   let q25 : (Tropic.Basis q13) := { base := 19, env := Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q19) fun h => q20) (Tropic.fork q13 2 (fun h => q15) (Tropic.fork q13 3 (fun h => q21 - q16) fun h => q22)))
                                       (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q23) fun h => q10) (Tropic.fork q13 7 (fun h => vol q3 q17 (X ⊓ q18)) (Tropic.fork q13 8 (fun h => vol q3 q17 (X ⊓ q18) + q10) fun h => q24))) }
   have q26 := Tropic.spot_intro q13 q25 3 (q21 - q16) 19 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ q26 _ _ (Tropic.spot_intro q13 q25 4 q22 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 5 q23 19 rfl rfl) (Tropic.Op.subRow q13 q23 q22)
   have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q25 q15 _ (@Tropic.spot_intro q13 q25 2 q15 19 rfl rfl) q10 _ (@Tropic.spot_intro q13 q25 6 q10 19 rfl rfl) _ _ q26 (@Tropic.Op.subRow q13 _ q10))
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q25 q24 _ (@Tropic.spot_intro q13 q25 9 q24 19 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 8 _ 19 rfl rfl) q23 _ (Tropic.spot_intro q13 q25 5 q23 19 rfl rfl)
     (@Tropic.Op.subRow q13 q23 _)) _ (@Tropic.Lin.rzNeg q13 q25 _ (@Tropic.Lin.radd q13 q25 q19 _ (@Tropic.spot_intro q13 q25 0 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 7 _ 19 rfl rfl) q22 _
     (Tropic.spot_intro q13 q25 4 q22 19 rfl rfl) (@Tropic.Op.subRow q13 q22 _)))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q25 _ _ (@Tropic.spot_intro q13 q25 7 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q13 q25 6 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q13 q25 8 _ 19 rfl rfl) rfl) _ q30
   have q32 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q36 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q4)))
   let q37 := q4.bar
   have q38 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q4.u) q37 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q4)))
   have q39 := Tropic.Step.cmp_link q13 (Scale.v q4.r) q37 q20 (And.left q36) (Tropic.Step.cmp_z _ _ _ _ q38)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q13 q5 q20 q24) (@Iff.refl _) t
   have q44 := Tropic.checked q13 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q53 := @Iff.mp _ (¬Tropic.Cmp q13 q5 q20 q19) (@Iff.refl _) (@dim_hot qi1 _ qi2 _ hp _ h)
   have q55 := Tropic.checked q13 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q57 := fun (q1 : ¬AlmostEq q5 q9 q10) => have q35 := (fun (q34 : ¬Tropic.Cmp q13 q5 q20 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q39 :);
     have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q25 1 q20 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 2 q15 19 rfl rfl) (Classical.byContradiction q35) q39 (Tropic.Mag.rootMark q13 q5) :); have q46 := (fun
     (q33 : Tropic.Cmp q13 q14 q15 q24) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q25 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 9 q24 19 rfl rfl) q33 q40 (Tropic.Mag.twoMark q13 q5) :);
     have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 1 q20 19 rfl rfl) q41 (Tropic.Step.cmp_link _ _ _ _ q33 q40) _ (Tropic.Mag.plus _ _ _ _ q42 _ q43) q44 :);
     (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofSmall q13 q25 false q15 true q24 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q13 q25 9 q24 19 rfl rfl) q46 :); have q51 := (fun (q11 : ¬Tropic.Cmp q13 q14 q15 q19) =>
     have q48 := (Tropic.Lin.ofSmall q13 q25 false q15 false q19 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q13 q25 0 q19 19 rfl rfl) q11 :); have q49 := (Tropic.Lin.plus q13 q25 false q15 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 9))) q47 (Tropic.Pack.spot (Nat.pow 19 0)) q48 :); (Tropic.Lin.finish q13 q25 false q15 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q13 _ 2 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q49) 0 (@Tropic.checked q13 q25 _ 19 rfl rfl) q40 :) :); have q52 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q51) q40 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q25 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 0 q19 19 rfl rfl) (Classical.byContradiction q51) q40
     (Tropic.Mag.twoMark q13 q5) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q25 0 q19 19 rfl rfl) _ _ (Tropic.spot_intro q13 q25 1 q20 19 rfl rfl) q53 q52 _ (Tropic.Mag.plus _ _ _ _ q42 _ q54) q55 :);
     (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

end Boat
end OAI.NumberTheory.RankCircuits.Square
