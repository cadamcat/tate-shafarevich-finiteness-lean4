-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

/-!
# Height and grading with rebate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.QGauge
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {P : NSA.Obj.{0}} {labels : HFinset P} [G.Light labels] {D : G.R} {sigX : Sig G}
variable (q : QGauge G P labels D sigX) {A B : sigX.Wire}

@[simp] theorem ht_bot : q.ht (⊥ : q.C.Zone A) = 0 := q.ht_isWeight.bot
theorem ht_nonneg (U : q.C.Zone A) : 0 ≤ q.ht U := q.ht_isWeight.nonneg U

theorem ht_image_le (U : q.C.Zone A) (f : sigX.Arr A B) :
    q.ht (U.image f) ≤ q.ht U :=
  (q.ht_isWeight).image_le U f

theorem ht_prod (U : q.C.Zone A) (V : q.C.Zone B) :
    q.ht (U.prod V) = q.ht U + q.ht V :=
  (q.ht_isWeight).prod U V

theorem ht_pi {I : NSA.Obj.{0}} [G.Small I] {W : I → sigX.Wire}
    (U : ∀ i, q.C.Zone (W i)) (hW : Legal W) (hU : Legal U) :
    q.ht (Zone.pi U) = Scale.sum (fun i => q.ht (U i)) :=
  (q.ht_isWeight).pi (hW := by exact fun I => hW I) (hU := by exact fun I => hU I) U

private theorem joint_image {G : Scale} {kx : Sig G} {C : HX G kx} {A B : kx.Wire}
    (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) :
    (U.prod V).image (f.comp (Knobs.fst A B) + Knobs.snd A B) = U.image f ⊔ V := by
  ext x
  simp [Zone.mem_sup,Zone.mem_image,Pin.exists_pair]
  aesop

private theorem joint_kernel {G : Scale} {kx : Sig G} {C : HX G kx} {A B : kx.Wire}
    (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) :
    ((U.prod V).ker (f.comp (Knobs.fst A B) + Knobs.snd A B)).image (Knobs.fst A B) =
    U.whereIn f V := by
  ext x
  simp [Zone.mem_image,Pin.exists_pair,add_eq_zero_iff_neg_eq]

/-- Grading on pairs. -/
theorem ht_whereIn
    (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    q.ht (U.whereIn f V) + q.ht (U.image f ⊔ V) +
      Scale.sumOn labels (fun p =>
        D * (U.image f).leak V - ((q.red p U).image f).leak (q.red p V)) ≤
    (1+q.δ) * (q.ht U + q.ht V) := by
  have g := q.ht_grade (U.prod V) (f.comp (Knobs.fst A B) + Knobs.snd A B)
  simp_rw [QBar.red_prod,joint_image,ht_prod] at g
  apply le_trans _ g
  apply add_le_add
  · rw [← joint_kernel]
    exact add_le_add_left (q.ht_image_le ..) _
  · refine Scale.sumOn_mono (G := G) labels (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (D * Zone.leak (Zone.image U f) V) J)) (Plot.app (Plot.app (Plot.app (Zone.legal_leak J)
      (legal_auto B J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto A J)) (legal_auto B J)) (Plot.app (Plot.app (Plot.app (q.legal_red J) ‹Plot x›) (legal_auto A J)) (legal_auto U J))) (legal_auto f J)))
      (Plot.app (Plot.app (Plot.app (q.legal_red J) ‹Plot x›) (legal_auto B J)) (legal_auto V J))))
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (D * Zone.dim (Zone.image U f ⊔ V)) J)) (Plot.app (Plot.app (Zone.legal_dim J) (legal_auto B J)) (Plot.app (Plot.app (Plot.app
      (Zone.legal_sup J) (legal_auto B J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto A J)) (legal_auto B J)) (Plot.app (Plot.app (Plot.app (q.legal_red J) ‹Plot x›) (legal_auto A J)) (legal_auto U J)))
      (legal_auto f J))) (Plot.app (Plot.app (Plot.app (q.legal_red J) ‹Plot x›) (legal_auto B J)) (legal_auto V J))))) fun p hp => ?_
    rw [Zone.leak_eq, Zone.leak_eq, q.dim_red_pos hp]
    exact le_of_eq (by ring)

theorem ht_whereIn_plain (U : q.C.Zone A) (f : sigX.Arr A B) (V : q.C.Zone B) :
    q.ht (U.whereIn f V) + q.ht (U.image f ⊔ V) ≤ q.ht U + q.ht V := by
  have g := q.ht_isWeight.grade (U.prod V) (f.comp (Knobs.fst A B) + Knobs.snd A B)
  rw [joint_image,ht_prod] at g
  rw [← joint_kernel]
  apply le_trans _ g
  exact add_le_add_left (q.ht_image_le ..) _

end OAI.NumberTheory.RankCircuits.QGauge
