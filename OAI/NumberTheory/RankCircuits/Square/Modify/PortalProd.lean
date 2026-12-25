-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Valid
public import OAI.NumberTheory.RankCircuits.HX.RollPi
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Portal

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {X Y Z X' Y' Z' : H.Obj}
  {s : Obs G}

section

variable (P : Portal X X') (Q : Portal Y Y')

abbrev prod : Portal (X ×ₕ Y) (X' ×ₕ Y') :=
  ⟨P.src ×ₕ Q.src, P.i.prod Q.i, P.j.prod Q.j⟩

theorem legal_prod : Legal (@prod G _ H) := by unfold prod; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                 fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_5) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_1 J_5)
  (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app
  (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Obj.legal_prod J_5) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app
  (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_5) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app
  (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5))))) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
  (plot_id J_5)))))))) (Plot.app (Plot.app
                                                          (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                            (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                            (plot_id J_5))))) a_5)) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.app (Plot.app (legal_i J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_i J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_prod J_5) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5)) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_j J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
    (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Plot.app (Plot.app (Plot.app (legal_j J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a_5))

theorem sees_prod {x : (X ×ₕ Y).El s} {x' : (X' ×ₕ Y').El s} :
    (P.prod Q).Sees x x' ↔ P.Sees x.fst x'.fst ∧ Q.Sees x.snd x'.snd := by
  simp [Sees,prod,El.exists_pair,El.ext_iff]
  aesop

theorem maps_fst : (P.prod Q).Maps P (Hom.fst ..) (Hom.fst ..) := by
  intro x x' h
  simpa using ((sees_prod ..).mp h).1

theorem maps_snd : (P.prod Q).Maps Q (Hom.snd ..) (Hom.snd ..) := by
  intro x x' h
  simpa using ((sees_prod ..).mp h).2

theorem maps_inl : P.Maps (P.prod Q) (Hom.inl ..) (Hom.inl ..) := by
  intro x x' h
  simp [sees_prod,h,Q.zero]

theorem maps_inr : Q.Maps (P.prod Q) (Hom.inr ..) (Hom.inr ..) := by
  intro x x' h
  simp [sees_prod,h,P.zero]

theorem lattice_prod :
    (P.prod Q).lattice = P.lattice.prod Q.lattice :=
  Curve.Bundle.range_prod_eq _ _

theorem ker_prod (f : X ⟶ₕ X') (g : Y ⟶ₕ Y') :
    (f.prod g).ker = f.ker.prod g.ker := by
  ext; simp [El.ext_iff]

variable {P Q} [H.Rolls] {B : G.R}

theorem rollIm_prod (B : G.R) :
    (X ×ₕ Y).rollIm B = (X.rollIm B).prod (Y.rollIm B) := by
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, El.exists_pair, El.ext_iff]

theorem Valid.prod (hp : P.Valid B) (hq : Q.Valid B) :
    (P.prod Q).Valid B where
  injective := by
    rw [← Hom.ker_eq_bot_iff]
    simp only [Portal.prod, ker_prod, hp.injective.ker, hq.injective.ker]
    ext; simp [El.ext_iff]
  suffix_le := by
    rw [lattice_prod, rollIm_prod]
    intro s x hx
    obtain ⟨e,f⟩ := Sub.mem_prod.mp hx
    exact Sub.mem_prod.mpr ⟨hp.suffix_le e,hq.suffix_le f⟩
  surjective := by
    rw [← Hom.range_eq_top_iff]
    simp only [Portal.prod, Curve.Bundle.range_prod_eq,
      hp.surjective.range, hq.surjective.range]
    ext; simp
  ker := by simp only [Portal.prod, ker_prod, hp.ker, hq.ker, rollIm_prod]

end

variable {I : NSA.Obj.{0}} [G.Small I]
  {A A' : I → H.Obj} (P : ∀ i, Portal (A i) (A' i))

abbrev pi : Portal (Πₕ i, A i) (Πₕ i, A' i) :=
  ⟨Πₕ i, (P i).src, Hom.block (fun i => (P i).i), Hom.block (fun i => (P i).j)⟩

theorem legal_pi : Legal (@pi G _ H) := by unfold pi; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => Plot.app (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_mk J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
  (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5)
  (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
  (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app
  (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a))) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app
  (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app
  (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a)))) (Plot.app
  (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
  (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app
                                                      (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                        (plot_id J_4))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (legal_i J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a)))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_block J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (legal_src J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (legal_j J_5) (Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)) (Plot.app (Plot.app (Plot.asLegal a_3 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) a)) (Plot.app (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))) a)))

theorem maps_eval (i : I)
    (hA : Legal A) (hA' : Legal A') (hP : Legal P) :
    (pi P).Maps (P i) (Hom.eval A i) (Hom.eval A' i) := by
  rintro _ _ ⟨z,rfl,rfl⟩
  exact ⟨z.eval i, by exact of_eq_true (Eq.trans (congr (congrArg And (Eq.trans (congrArg (Eq (Hom.apply (P i).i (El.eval z i))) (Hom.eval_block (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app
    (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (id fun I => hA I) (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_i J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)))) (eq_self
    (Hom.apply (P i).i (El.eval z i))))) (Eq.trans (congrArg (Eq (Hom.apply (P i).j (El.eval z i))) (Hom.eval_block (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a))
    (Plot.app (hP J) a)) (id fun I => hA' I) (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_j J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)))) (eq_self (Hom.apply (P i).j (El.eval z i)))))
    (and_self True))⟩

theorem maps_single (i : I)
    (hA : Legal A) (hA' : Legal A') (hP : Legal P) :
    (P i).Maps (pi P) (Hom.single A i) (Hom.single A' i) := by
  rintro _ _ ⟨z,rfl,rfl⟩
  exact ⟨Hom.single (fun i => (P i).src) i z, by exact of_eq_true (Eq.trans (congr (congrArg And (Eq.trans (congrFun' (congrArg Eq (Hom.block_single (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app
    (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (id fun I => hA I) (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_i J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)))) (Hom.apply
    (Hom.single A i) (Hom.apply (P i).i z))) (eq_self (Hom.apply (Hom.single A i) (Hom.apply (P i).i z))))) (Eq.trans (congrFun' (congrArg Eq (Hom.block_single (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app
    (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (id fun I => hA' I) (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_j J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app
    (hP J) a)))) (Hom.apply (Hom.single A' i) (Hom.apply (P i).j z))) (eq_self (Hom.apply (Hom.single A' i) (Hom.apply (P i).j z))))) (and_self True))⟩

theorem lattice_pi
    (hA : Legal A) (hA' : Legal A') (hP : Legal P) :
    (pi P).lattice = Sub.pi (fun i => (P i).lattice) := by
  exact Hom.range_block (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (hB := by exact fun I => hA I)
    (hg := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_i J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (g:=fun i => (P i).i)

theorem valid_pi [H.Rolls] {B : G.R} (h : ∀ i, (P i).Valid B)
    (hA : Legal A) (hA' : Legal A') (hP : Legal P) :
    (pi P).Valid B where
  injective := by
    rw [← Hom.ker_eq_bot_iff]
    exact of_eq_true
            (Eq.trans
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (Hom.ker_block
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app
                            (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a))
                            (Plot.app (hP J) a))
                      (id fun I => hA I)
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app (Plot.app (Plot.app (legal_i J) (Plot.app (hA J) a)) (Plot.app (hA' J) a))
                            (Plot.app (hP J) a)))
                    (Eq.trans
                      (congrArg Sub.pi
                        (funext fun i => (fun x_0 => (fun x_0 => Hom.Injective.ker (h x_0).injective) x_0) i))
                      Sub.pi_bot)))
                ⊥)
              (eq_self ⊥))
  suffix_le := by
    rw [lattice_pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hP := by exact fun I => hP I) P, rollIm_pi (hF := by exact fun I => hA I)]
    exact Sub.pi_mono (hA := by exact fun I => hA I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_lattice J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (fun i =>
      (h i).suffix_le)
  surjective := by
    rw [← Hom.range_eq_top_iff]
    exact of_eq_true
            (Eq.trans
              (congrFun'
                (congrArg Eq
                  (Eq.trans
                    (Hom.range_block
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app
                            (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a))
                            (Plot.app (hP J) a))
                      (id fun I => hA' I)
                      (id fun I_1 =>
                        plot_fun fun J r x a =>
                          Plot.app (Plot.app (Plot.app (legal_j J) (Plot.app (hA J) a)) (Plot.app (hA' J) a))
                            (Plot.app (hP J) a)))
                    (Eq.trans
                      (congrArg Sub.pi
                        (funext fun i =>
                          (fun x_0 => (fun x_0 => Hom.Surjective.range (h x_0).surjective) x_0) i))
                      (Sub.pi_top (id fun I => hA' I)))))
                ⊤)
              (eq_self ⊤))
  ker := by exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.ker_block (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)) (id
    fun I => hA' I) (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_j J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a))) (congrArg Sub.pi (funext fun i => (fun x_0 => (fun x_0 =>
    (h x_0).ker) x_0) i)))) (rollIm_pi (id fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_src J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hP J) a)))) (eq_self (Sub.pi fun i => rollIm (P i).src B)))

end Portal
end OAI.NumberTheory.RankCircuits.Square
