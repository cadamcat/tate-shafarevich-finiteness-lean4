-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.Flux.Slip
public import OAI.NumberTheory.EllipticRank.Flux.Slots
public import OAI.NumberTheory.EllipticRank.HX.Pavilion

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Slip
open HX.Obj

variable {K : NSA.Obj.{0}} [z.G.Small K]
variable {t : Template m.C}

private theorem pack_warn {f} (k : Packing (fun _ : I => p.deck J) (p.deck K) f)
    (v : I → z.G.R) (U : I → (p.V.pow J).Sub)
    (h : ∀ i, (p.deck J).security (U i) ≤ v i)
    (lv : Legal v) (l : Legal U) :
    (p.deck K).security (f.image (.pi U)) ≤ Scale.sum v := by
  have e := score_security.pack (hU := by exact fun I => l I) k U
  have g := Scale.sum_mul (-1) (show Legal fun i => (p.deck J).security (U i) by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Seat.legal_security J_1) (legal_auto (deck p J) J_1)) (Plot.app (l J_1) ‹Plot x›))
  simp only [neg_one_mul] at g
  rw [g] at e
  rw [neg_inj.mp e]
  exact Scale.sum_mono (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Seat.legal_security J_1) (legal_auto (deck p J) J_1)) (Plot.app (l J_1) ‹Plot x›)) lv h

private theorem pack_pay {f} (k : Packing (fun _ : I => p.deck J) (p.deck K) f)
    (x : I → p.Slip t J) (l : Legal x) (y : p.Slip t K)
    (e : y.1 = (Sector.pi (fun i => (x i).1) (by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (pow p.V J) J_1) (by exact fun I_1 => plot_fun fun J_1 r x_1 a => plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))).image f)
    (w : y.width = Scale.sum (fun i => (x i).width)) (j) :
    y.pay j = Scale.sum (fun i => (x i).pay j) := by
  unfold pay
  rw [e,Sector.lo_image,Sector.hi_image,Sector.lo_pi,Sector.hi_pi,w,
    (score_price j).pack k _ _, (score_price j).pack k _ _,Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  exacts [fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (legal_width J_1) (Plot.app (l J_1) ‹Plot x_1›), fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Seat.legal_price J_1) (legal_auto (deck p J) J_1))
    (legal_auto j J_1)) (Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))), fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Seat.legal_price J_1)
    (legal_auto (deck p J) J_1)) (legal_auto j J_1)) (Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))), fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app
    (Scale.legal_sub J_1) (Plot.app (Plot.app (Plot.app (Seat.legal_price J_1) (legal_auto (deck p J) J_1)) (legal_auto j J_1)) (Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app
    (l J_1) ‹Plot x_1›))))) (Plot.app (Plot.app (Plot.app (Seat.legal_price J_1) (legal_auto (deck p J) J_1)) (legal_auto j J_1)) (Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app
    (l J_1) ‹Plot x_1›)))), fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto (6 * p.target j) J_1)) (Plot.app (legal_width J_1) (Plot.app (l J_1) ‹Plot x_1›)), fun I_1 => plot_fun
    fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›)), fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto
    (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))]

/-- Combining slips via a packing; template stacks, score accounting exact. -/
theorem reel (room : hcard I * hcard J ≤ hcard K) (x : I → p.Slip t J) (l : Legal x) :
    ∃ y : p.Slip t K, Legal y ∧ y.pen ≤ Scale.sum (fun i => (x i).pen) ∧
      y.warn ≤ Scale.sum (fun i => (x i).warn) ∧
      y.width = Scale.sum (fun i => (x i).width) ∧
      ∀ j, y.pay j = Scale.sum (fun i => (x i).pay j) := by
  obtain ⟨f,k⟩ := p.slots room
  let s := (Sector.pi (hA := by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (pow p.V J) J_1) (hu := by exact fun I_1 => plot_fun fun J_1 r x_1 a => plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›)) (fun i => (x i).1)).image f
  obtain ⟨g,e⟩ := Sector.pavilion (hA := by exact fun I_1 => plot_fun fun J_1 r x a => legal_auto (pow p.V J) J_1) (ha := by exact fun I_1 => plot_fun fun J_1 r x_1 a => plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›)) (fun i =>
    (x i).1) k.injective
  change _ ≃ₕ s.obj at g
  let y : p.Slip t K :=
    ⟨s,fun j => g.hom.image (.pi fun i => (x i).2 j)⟩
  have ly : Legal y := by unfold y; exact fun I_1 => plot_sigma_mk (α := fun i => Sector (pow p.V K)) (T := Space.hom (internalSpace Dyn) m.C.zoneSpace) (γ := fun i s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (y := fun i j =>
                            Hom.image g.hom (Sub.pi fun i => (x i).snd (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) j)) (legal_auto s I_1) (plot_fun (α := fun i => NSA.Obj.El t.N) (β := fun i x => Obj.Sub (Sector.obj s))
    fun J_1 r x_1 a => Plot.app (α := fun i => Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))))) (β := fun i x => Obj.Sub
    (Sector.obj s)) (Plot.app (α := fun i => (Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)))) ⟶ₕ Sector.obj s) (β := fun i x_2 => Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ
    (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)))) → Obj.Sub (Sector.obj s)) (Plot.app (α := fun i => HX.Obj m.C) (β := fun i x_2 => ((Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst
    (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)))) ⟶ₕ x_2) → Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)))) → Obj.Sub x_2)
    (Plot.app (α := fun i => HX.Obj m.C) (β := fun i x => {Y : HX.Obj m.C} → (x ⟶ₕ Y) → Obj.Sub x → Obj.Sub Y) (Hom.legal_image J_1) (x := fun i => Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub
    (Sector.obj s)))) (legal_auto (Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)))) J_1)) (legal_auto (Sector.obj s) J_1)) (legal_auto g.hom J_1)) (x := fun i => Sub.pi fun i_1 =>
    (x i_1).snd (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (x_1 i)) (Plot.app (α := fun i => (i : NSA.Obj.El I) → Obj.Sub (Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))))) (β := fun i x_2 =>
    Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El I), Sector.obj ((x i).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))))) (Plot.app (α := fun i => NSA.Obj.El I → HX.Obj m.C) (β := fun i x =>
    ((i : NSA.Obj.El I) → Obj.Sub (x i)) → Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El I), x i)) (Plot.app (α := fun i => Scale.Small z.G I) (β := fun i x =>
    {A : NSA.Obj.El I → HX.Obj m.C} → ((i : NSA.Obj.El I) → Obj.Sub (A i)) → Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El I), A i)) (Plot.app (α := fun i => Obj) (β := fun i x =>
    [Scale.Small z.G x] → {A : NSA.Obj.El x → HX.Obj m.C} → ((i : NSA.Obj.El x) → Obj.Sub (A i)) → Obj.Sub (G := z.G) (kx := Input.sig z) (C := m.C) (Πₕ (i : NSA.Obj.El x), A i)) (Sub.legal_pi J_1) (legal_auto I J_1)) (x := fun i =>
    ‹Scale.Small z.G I›) (plot_proof (p := fun i => Scale.Small z.G I) fun i => ‹Scale.Small z.G I›)) (x := fun i i_1 =>
    Sector.obj ((x i_1).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub
      (Sector.obj s)))) (plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x => HX.Obj m.C) fun J_2 r x_2 a => Plot.app (α := fun i => Sector (pow p.V J)) (β := fun i x => HX.Obj m.C) (Plot.app (α := fun i => HX.Obj m.C) (β := fun i x => Sector x → HX.Obj m.C) (Sector.legal_obj J_2) (legal_auto (pow p.V J) J_2)) (x := fun i => (x (x_2 i)).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))) (plot_sigma_fst (α := fun i => Sector (pow p.V J)) (γ := fun i s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Slip p t J) (l J_2) (x := fun i => x_2 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_2›)))) (x := fun i i_1 => (x i_1).snd (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (x_1 i)) (plot_fun (α := fun i => NSA.Obj.El I) (β := fun i x_2 => Obj.Sub (Sector.obj ((x x_2).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))))) fun J_2 r x_2 a => Plot.app (α := fun i => NSA.Obj.El t.N) (β := fun i x_3 => Obj.Sub (Sector.obj ((x (x_2 i)).fst (β := fun s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s))))) (plot_sigma_snd (α := fun i => Sector (pow p.V J)) (γ := fun i s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (x := fun i => x (x_2 i)) (Plot.app (α := fun i => NSA.Obj.El I) (β := fun i x => Slip p t J) (l J_2) (x := fun i => x_2 i) ‹Plot (α := fun i => NSA.Obj.El I) (S := internalSpace Dyn) x_2›)) (x := fun i => x_1 (ieval r i)) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El t.N) (T := internalSpace Dyn) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El t.N) ‹Plot (α := fun i => NSA.Obj.El t.N) (S := internalSpace Dyn) x_1› J_2) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r J_2) (plot_id J_2))))))
  obtain ⟨r,h⟩ := t.stack (by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_obj J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))) (u := fun i => (x i).2)
    (by exact fun I_1 => plot_fun fun J_1 r x_1 a => plot_sigma_snd (Plot.app (l J_1) ‹Plot x_1›)) g
  change ∀ i, t.emit y.2 i = _ at r
  have w : y.width = Scale.sum (fun i => (x i).width) :=
    g.bijective.dim_eq.symm.trans (dim_pi (hA := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_obj J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))) _)
  refine ⟨y,ly,h,(y.warn_le ly).mpr ?_,w,pack_pay k x l y rfl w⟩
  have a i := ((x i).warn_le (by exact fun I_1 => Plot.app (l I_1) (legal_auto i I_1))).mp le_rfl
  refine ⟨⟨pack_warn (lv := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (legal_warn J_1) (Plot.app (l J_1) ‹Plot x_1›))
    (l := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_lo J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))) k _ _ (fun i => (a i).1.1),pack_warn
    (lv := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (legal_warn J_1) (Plot.app (l J_1) ‹Plot x_1›))
    (l := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Sector.legal_hi J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))) k _ _ (fun i => (a i).1.2)⟩,fun j => ?_⟩
  have eq : y.signal j = f.image (.pi fun i => (x i).signal j) := by
    rw [signal, r]
    exact e _ (by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (t.legal_emit J_1) (Plot.app (Plot.app (Sector.legal_obj J_1) (legal_auto (pow p.V J) J_1)) (plot_sigma_fst (Plot.app (l J_1) ‹Plot x_1›))))
                    (plot_sigma_snd (Plot.app (l J_1) ‹Plot x_1›))) (legal_auto j J_1))
  rw [eq]
  exact pack_warn (lv := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (legal_warn J_1) (Plot.app (l J_1) ‹Plot x_1›))
    (l := by exact fun I_1 => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_signal J_1) (Plot.app (l J_1) ‹Plot x_1›)) (legal_auto j J_1)) k _ _ (fun i => (a i).2 j)

theorem pad (room : hcard J ≤ hcard K) (x : p.Slip t J) (l : Legal x) :
    ∃ y : p.Slip t K, Legal y ∧ y.pen ≤ x.pen ∧ y.warn ≤ x.warn ∧
      y.width = x.width ∧ y.pay = x.pay := by
  have e : hcard (fixed Unit) = 1 := by (suffices q0 : @Eq ℕ (Nat.card Unit) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                                            have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit) q1 q2
                                            have q4 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed Unit)) _ q3
                                            have q5 := Transfer.tr_eq _ _ (hcard (fixed Unit)) _ _ _ q4 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                            exact Transfer.finish _ _ q5 (fun (q6 : ShelfModel.Sample) => q0))); simp
  have r : z.G.res (hcard (fixed Unit)) = 1 := by
    rw [e]
    rw [show ((1 : ℕˢ) : ℝˢ) = 1 by (suffices q0 : @Eq ℝ (@Nat.cast ℝ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) 1 from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                        have q2 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 1)
                                        have q3 := Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast 1) _ q2
                                        have q4 := Transfer.tr_eq _ _ (hnatCast 1) _ _ _ q3 (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                        exact Transfer.finish _ _ q4 (fun (q5 : ShelfModel.Sample) => q0))); simp]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Scale.R.val (Scale.res z.G 1)
     let q5 := Tropic.Step.one q3
     let q7 := 1 - q4
     have q8 := Tropic.X.G.sub _ _ _ _ q7 (XRTrop.up z.G q5 (Tropic.X.G.one q3 XRTrop.arch)) (XRTrop.val z.G (Scale.res z.G 1)) (Tropic.Op.subRow q3 q5 q4)
     have q9 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G 1) (@Scale.R.mod z.G 1)
     have q10 := Iff.refl (¬Grow (Scale.v z.G) 1 q7)
     have q13 := fun (q6 : ¬Tropic.Good q3 false false q7) => have q11 := (Tropic.X.G.lower _ _ _ q8 rfl q6 :); (@Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q5 q7) q10 q9 q11 :)
     have q14 := Tropic.Step.of_zero q3 q7 true (Classical.byContradiction q13)
     let q15 := Tropic.Op.sub q3 q4 q5
     let q16 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
     have q17 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))
     have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q19 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q18 q17
     have q20 := Tropic.X.NF.sub _ q5 _ q7 _ _ _ (Tropic.Op.subRow q3 q5 q4) (Tropic.X.NF.one q3) (Tropic.X.NF.atom q3 q4) q19
     have q21 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
     have q23 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q21 q18 q22
     have q24 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ q16 q20 q14) q23
     have q25 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
     have q27 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q25 q26
     have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q5) (Tropic.X.NF.atom q3 q4) (Tropic.X.NF.one q3) q27
     have q29 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q24 q28) (@Tropic.X.D.doneNeg q3 _ q15 q16 _ (@Tropic.X.D.good q3 _ q15 _ q7 q16 q20 (@Tropic.Step.of_zero q3 q7 _ (Classical.byContradiction q13))) q28 q23)
     have q30 := @Iff.mpr (@Eq (NSA.Obj.El (fixed ℝ)) q4 (@Scale.R.val z.G 1)) (Tropic.Good q3 false false q15) (Tropic.Op.eqSub q3 q4 q5) q29
     have q32 := fun (q1 : ¬Scale.res z.G 1 = 1) => q1 (Iff.mpr (@RTrop.eq z.G (Scale.res z.G 1) 1) q30)
     exact Classical.byContradiction q32)
  obtain ⟨y,ly,pn,w,b,h⟩ := reel (K := K) (by rw [e,one_mul]; exact room)
    (fun _ : fixed Unit => x) (by exact fun I => plot_fun fun J r x a => l J)
  simp only [Scale.sum_const,r,one_mul] at pn w b h
  exact ⟨y,ly,pn,w,b,funext h⟩
