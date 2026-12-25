-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Orbit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def window : v.Window where
  L := p.l
  H := p.h ⊔ p.l
  tight_L := p.tl
  tight_H := v.tight_sup p.th p.tl
  ord := le_sup_right
  large := by
    have r := v.mass_mono p.th (v.tight_sup p.th p.tl) le_sup_left
    have b : 1/2 ≤ v.mass (p.h ⊔ p.l) - v.mass p.l :=
      p.width.trans (sub_le_sub_right r _)
    rw [mass,mass,←sub_div,le_div_iff₀ (dim_pos p.live)] at b
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (Sub.dim (v.pass (p.h ⊔ p.l)) - Sub.dim (v.pass p.l))
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (@Scale.R.val G 2)
     have q8 := Tropic.Op.scaleMul _ _ _ q7 _ _ (Tropic.Op.divRow q4 q5 2) (Tropic.Op.oneRow q4)
     have q9 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
     let q10 := Scale.R.val (dim O)
     have q11 := Tropic.Op.scaleMul q4 q7 q10 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) 2 1 rfl (Tropic.Op.chain _ q7 _ 1 1 _ _ q8 q9)
     let q12 := Scale.R.val (Sub.dim (v.pass (p.h ⊔ p.l))) - Scale.R.val (Sub.dim (v.pass p.l))
     have q13 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 15) (@Tropic.fork q4 (nat_lit 1) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G (1 / 2)) q10) (fun h => q10)) (@Tropic.fork q4 (nat_lit 2) (fun (h : ℕ) => @Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12)
       (Tropic.fork q4 3 (fun h => q12) fun h => q5)))) 0 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) 15 rfl rfl
     have q14 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 15) (@Tropic.fork q4 (nat_lit 1) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G (1 / 2)) q10) (fun h => q10)) (@Tropic.fork q4 (nat_lit 2) (fun (h : ℕ) => @Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12)
       (Tropic.fork q4 3 (fun h => q12) fun h => q5)))) 1 q10 15 rfl rfl
     have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q11) _ (@Tropic.Lin.rzTimes q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) q12 _
       (@Tropic.spot_intro q4 _ 3 q12 15 rfl rfl) _ _ q13 (@Tropic.Op.subRow q4 _ q12)) 2)
     have q22 := fun (q20 : ¬Tropic.Cmp q4 (Scale.v ledgerD) q5 q10) => @Iff.mp _ (¬¬Grow (Scale.v ledgerD) 1 q10) (Iff.refl (¬Scale.Tiny ledgerD q10)) (@live G H κ C κ₂ E V O v tokens p) (@Iff.mpr _ _ (@Iff.refl _) q20)
     let q24 := Q 510000000
     have q26 := fun (q23 : Tropic.Good q4 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q4 true true q24) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q24) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q24 true q23)
     have q27 := Tropic.Step.cmp_link q4 (Scale.v ledgerD) q24 q5 (@And.right _ _ (@QS_cmp _)) q26
     have q28 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q27
     have q32 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 15) (@Tropic.fork q4 (nat_lit 1) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G (1 / 2)) q10) (fun h => q10)) (@Tropic.fork q4 (nat_lit 2) (fun (h : ℕ) => @Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12)
       (Tropic.fork q4 3 (fun h => q12) fun h => q5)))) 3 q12 15 rfl rfl
     have q34 := Tropic.spot_intro q4 (@Tropic.Basis.mk q4 (nat_lit 15) (@Tropic.fork q4 (nat_lit 1) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val G (1 / 2)) q10) (fun h => q10)) (@Tropic.fork q4 (nat_lit 2) (fun (h : ℕ) => @Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12)
       (Tropic.fork q4 3 (fun h => q12) fun h => q5)))) 2 (@Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12) 15 rfl rfl
     have q35 := @Iff.mp (Scale.R.val (1 / 2 * dim O) ≤ q2) (@Tropic.Good q4 true true (@Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12))
       (@Tropic.Op.leSub q4 _ q12) (@Iff.mp _ _ (@RTrop.le G _ _) b)
     have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q34 q35) 2
     have q39 := @Iff.mp _ (Tropic.Good q4 true false q10) (@RTrop.le G 0 (dim O)) (@dim_nonneg G κ C O)
     have q41 := fun (q38 : Tropic.Good q4 true true q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q27 (Tropic.Step.sign_zero _ _ q39 q38)
     have q43 := fun (q1 : ¬¬Scale.Tiny ledgerD q2) => have q18 := (fun (q17 : ¬¬Grow (Scale.v ledgerD) 1 q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q19 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v ledgerD) q5 q12) (@Iff.refl _)
       (Classical.byContradiction q18) :); have q31 := (fun (q16 : Tropic.Promo q4 true q10 q12) => have q29 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) q28 :);
       have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 q5 15 rfl rfl) q19 q29 _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _
       (@Tropic.spot_intro q4 _ 4 q5 15 rfl rfl) q10 _ q14 (Classical.byContradiction q22) q27 (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ q10 _ q14 q12 _ (@Tropic.spot_intro q4 _ 3 q12 15 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q16) q28 (@Tropic.Mag.twoMark q4 _))) (@Tropic.checked q4 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q33 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q31) 2 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q15) _ (Tropic.Lin.plus _ _ _ _ _ q33 _ q36) :);
       (Tropic.Lin.finish q4 (@Tropic.Basis.mk q4 (nat_lit 15) (@Tropic.fork q4 (nat_lit 1) (@Tropic.fork q4 (nat_lit 0) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G
          (1 / 2)) q10) (fun h => q10)) (@Tropic.fork q4 (nat_lit 2) (fun (h : ℕ) => @Tropic.Op.sub q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G (1 / 2)) q10) q12) (Tropic.fork q4 3
          (fun h => q12) fun h => q5)))) true q10 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 15 0)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) q37 0
          (@Tropic.checked q4 _ _ 15 rfl rfl) q41 :)
     exact Classical.byContradiction q43)

def sector := p.l.through (p.h ⊔ p.l)
abbrev space := p.sector.obj

theorem peak : p.sector.hi = p.h.lo ⊔ p.l.hi := by
  change (p.h.lo ⊔ p.l.lo) ⊔ p.l.hi = _
  rw [sup_assoc,sup_eq_right.mpr p.l.le]

theorem room : p.space.dim = p.h.lo.leak p.l.hi := by
  change p.sector.obj.dim = _
  rw [Sector.dim_obj,p.peak,Sub.leak_eq]; rfl

/-- Interpret a token as a cut on the actual through-space. -/
def image (x : V.Sector) : p.space.Sub := p.sector.down (p.h ⊓ x).lo

theorem legal_image : Legal p.image := by unfold image; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_down J) (legal_auto V J)) (legal_auto (sector p) J)) (Plot.app (Plot.app (Sector.legal_lo J)
  (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (legal_auto p.h J)) ‹Plot x›))

theorem image_mono : Monotone p.image := fun _ _ h =>
  p.sector.down_mono (inf_le_inf le_rfl h.1)

theorem read (x) : p.sector.up (p.image x) = (p.h ⊓ x).lo ⊔ p.l.hi := by
  have h : (p.h ⊓ x).lo ≤ p.sector.hi := by
    rw [p.peak]; exact inf_le_left.trans le_sup_left
  rw [image,Sector.up_down,inf_eq_left.mpr h]
  rfl

theorem image_live {x} (t : v.Tight x) : p.window.Live (p.image x) := by
  refine ⟨(p.h ⊓ x) ⊔ p.l,v.tight_sup (v.tight_inf p.th t) p.tl,
    le_sup_right,sup_le_sup inf_le_left le_rfl,?_⟩
  change ((p.h ⊓ x).lo ⊔ p.l.lo) ⊔ p.l.hi = p.sector.up _
  rw [p.read,sup_assoc,sup_eq_right.mpr p.l.le]

@[simp] theorem image_south : p.image v.south = ⊥ := by
  apply p.sector.up_injective
  rw [p.read,inf_eq_right.mpr p.th.1]
  exact sup_eq_right.mpr (p.tl.1.1.trans p.l.le)

@[simp] theorem image_north : p.image v.north = ⊤ := by
  apply p.sector.up_injective
  rw [p.read,inf_eq_left.mpr p.th.2.1]
  exact p.peak.symm

theorem leaf (x) : p.sector.up (p.image x) ≤ (p.l ⊔ x).hi := by
  rw [p.read,Sector.hi_sup]
  exact sup_le (inf_le_right.trans (x.le.trans le_sup_right)) le_sup_left

/-- A read piece paid off by enlarging the low endpoint. -/
theorem payLow (y : p.space.Sub) {k : V.Sector}
    (g : p.sector.up y ≤ k.hi) :
    y.dim + p.h.lo.leak k.hi ≤ p.space.dim := by
  have a : p.h.lo ≤ p.sector.hi := by rw [p.peak]; exact le_sup_left
  have b := (Sub.leak_anti_right p.h.lo g).trans (Sub.leak_mono_left a _)
  have e := p.sector.leak_up ⊤ y
  rw [Sector.up_top] at e
  rw [e,Sub.leak_eq ⊤,top_sup_eq,Sub.dim_top] at b
  exact (le_sub_iff_add_le'.mp b)

/-- If after shrinking high endpoint read pieces cover it in the projection,
then the capacity drop pays for their spanning gap. -/
theorem payHigh (y : p.space.Sub) {u : V.Sector}
    (g : u.lo ≤ p.sector.up y) :
    u.lo.leak p.l.hi ≤ y.dim := by
  apply (Sub.leak_mono_left g _).trans
  have e := p.sector.leak_up y ⊥
  rw [Sector.up_bot] at e
  change (p.sector.up y).leak p.l.hi = _ at e
  rw [e]
  exact sub_le_self _ (Sub.dim_nonneg _)

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
