-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

theorem LR_cases (x : Store s) : (∃ y, L s y = x) ∨ ∃ y, R s y = x := by
  (suffices q0 : ∀ {s : Alphabet} (x : Alphabet.Store s), (∃ y, DFunLike.coe (Alphabet.channel s Bool false) y = x) ∨ ∃ y, DFunLike.coe (Alphabet.channel s Bool true) y = x from (by
      set_option backward.isDefEq.respectTransparency false in
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run i)))
        (q6 : Rep q4.stage x q5) => have q17 := (fun (q7 : Store s) (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage q7 q9) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@channel._proof_1 (fixed Bool) s
        (std false)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q11 (@Transfer.tr_std _ Type Bool)) (@Transfer.tr_std _ Bool _)) :); have q13 := (@Transfer.Prog.models_push q8.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (L s) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i =>
        Alphabet.channel (q2 (q4.run (q8.run i))) Bool false) q11 q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q7 _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.fn._proof_1 s (L s) q7) _ q14 :); (Transfer.tr_eq _ _ (Socket.fn (L s) q7) _ _ _ q15 (Rep.reidx q6 q8) :) :); have q18 := (Transfer.tr_ex (stores s) _ (fun y => Socket.fn (L s) y = x) (fun i y => DFunLike.coe
        (Alphabet.channel (q2 (q4.run i)) Bool false) y = q5 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q4))) q17 :);
        have q29 := (fun (q19 : Store s) (q20 : Reidx q4.stage) (q21 : (i : ShelfModel.Sample) → Alphabet.Store (q2 (q4.run (q20.run i)))) (q22 : Rep q20.stage q19 q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ (fun i => q2 (q4.run (q20.run i))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q3 q4) q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@channel._proof_1 (fixed Bool) s (std true)) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q23 (@Transfer.tr_std _ Type Bool)) (@Transfer.tr_std _ Bool _)) :); have q25 := (@Transfer.Prog.models_push q20.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (R s) (fun i => ⟨PUnit.unit, q2 (q4.run (q20.run i))⟩) (fun i =>
        Alphabet.channel (q2 (q4.run (q20.run i))) Bool true) q23 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Store ρ.1.2) (stores s) _ q19 _ q21 q25 q22 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Socket.fn._proof_1 s (R s) q19) _ q26 :); (Transfer.tr_eq _ _ (Socket.fn (R s) q19) _ _ _ q27 (Rep.reidx q6 q20) :) :); have q30 := (Transfer.tr_ex (stores s) _ (fun y => Socket.fn (R s) y = x) (fun i y => DFunLike.coe
        (Alphabet.channel (q2 (q4.run i)) Bool true) y = q5 i) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (Rep.reidx q3 q4))) q29 :); have q32 := (fun
        (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q18 q30) q32 :); (Transfer.doneBase q4.stage _ q33 :) :); (Transfer.discharge _ _ (stores s) _ _
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q36 :)
      exact Transfer.doneClose _ _ q38); clear s LR_cases x; intro s x)
  obtain ⟨(_|_),y,e⟩ := Alphabet.channel_surj (I := Bool) x
  · exact .inl ⟨_,e⟩
  · exact .inr ⟨_,e⟩

theorem Market.Ready.pair {M : Market b} {f i : Socket s}
    (r : M.Ready o f) (t : M.Ready o i) (a : f.Apart i) :
    ∃ k : Socket s, M.Ready o k ∧ k.comp (L s) = f ∧ k.comp (R s) = i := by
  obtain ⟨k,rfl,rfl⟩ := from_pair a
  obtain ⟨_,d,hl⟩ := r
  obtain ⟨_,e,hr⟩ := t
  refine ⟨k,⟨_,d.sup e,?_⟩,rfl,rfl⟩
  intro x m
  obtain ⟨y,rfl⟩ := k.mem_range.mp m
  rcases LR_cases y with ⟨z,rfl⟩|⟨z,rfl⟩ <;> rw [← Socket.comp_apply]
  · exact Board.area_mono le_sup_left (hl (Socket.mem ..))
  · exact Board.area_mono le_sup_right (hr (Socket.mem ..))

namespace Motor
open Knobs

theorem Point.prod_ext {p q : H.Point o (prod A B)}
    (l : H.act (fst A B) p = H.act (fst A B) q)
    (r : H.act (snd A B) p = H.act (snd A B) q) : p = q := by
  rw [← act_id p,← act_id q,← Coherent.sum_id A B,act_add_map,act_add_map]
  simp only [act_comp,l,r]

variable (H)

def pair (x : H.Signal A) (y : H.Signal B) : H.Signal (prod A B) :=
  H.send (inl A B) x + H.send (inr A B) y

theorem legal_pair : Legal (@pair _ _ _ _ H) := by unfold pair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                                     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2)
                                                     (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Expr ρ.1.2 ρ.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
  (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.app (Coherent.legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
  (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_send H J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Coherent.legal_prod J_3)
  (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Coherent.legal_inl J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Coherent.legal_prod J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Coherent.legal_inr J_3) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
  (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›))

@[simp] theorem fst_pair (x : H.Signal A) (y : H.Signal B) :
    H.send (fst A B) (H.pair x y) = x := by
  rw [pair,send_add,← send_comp,← send_comp,Coherent.fst_inl,Coherent.fst_inr]
  simp

@[simp] theorem snd_pair (x : H.Signal A) (y : H.Signal B) :
    H.send (snd A B) (H.pair x y) = y := by
  rw [pair,send_add,← send_comp,← send_comp,Coherent.snd_inl,Coherent.snd_inr]
  simp

/-- Product ticket via left and right sockets. -/
def product (E : H.Ticket A) (F : H.Ticket B) : H.Ticket (prod A B) :=
  let w := E.into (L s)
  let v := F.into (R s)
  ⟨w.g ⊔ v.g,H.pair w.x v.x,w.ok.sup v.ok,(w.good.send _).add (v.good.send _)⟩

theorem legal_product : Legal (@product _ _ _ _ H) := by unfold product; (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q5 := K.toKnobs
                                                                                   let q15 := H.toLayout
                                                                                   have q29 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type 1)))
                                                                                   have q64 := fun {q58 : q5.Wire} {q59 : q5.Wire} (q60 : Ticket H q58) (q61 : Ticket H q59) => have q62 := (@Card.ok s G b (q15.port q58) (Card.into q60
                                                                                     (L s)) :); have q63 := (@Card.ok s G b (q15.port q59) (Card.into q61 (R s)) :); (Budget.Ok.sup q62 q63 :)
                                                                                   have q73 := fun {q65 : q5.Wire} {q66 : q5.Wire} (q67 : Ticket H q65) (q68 : Ticket H q66) => have q69 := (@Card.good s G b (q15.port q65) (Card.into q67
                                                                                     (L s)) :); have q70 := (@Budget.Good.send _ _ _ _ _ _ (prod q65 q66) _ q69 (inl q65 q66) :); have q71 := (@Card.good s G b (q15.port q66) (Card.into q68
                                                                                     (R s)) :); have q72 := (@Budget.Good.send _ _ _ _ _ _ (prod q65 q66) _ q71 (inr q65 q66) :); (Budget.Good.add q70 q72 :)
                                                                                   exact fun (q1 : Probe) => have q79 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → q5.Wire) (q6 : Plot q4) =>
                                                                                     have q77 := (fun (q7 : Probe) (q8 : Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : Obj.El q7.obj → q5.Wire) (q10 : Plot q9) => have q75 := (fun (q11 : Probe)
                                                                                     (q12 : Obj.El (NSA.Arr q11.obj q7.obj)) (q13 : (j : Obj.El q11.obj) → Ticket H (q4 (ieval q8 (ieval q12 j)))) (q14 : Plot q13) => have q57 := (fun
                                                                                     (q16 : Probe) (q17 : Obj.El (NSA.Arr q16.obj q11.obj)) (q18 : (j : Obj.El q16.obj) → Ticket H (q9 (ieval q12 (ieval q17 j)))) (q19 : Plot q18) =>
                                                                                     have q20 := (Plot.app (@legal_ieval_const q16.obj q11.obj q17 q16) (plot_id q16) :); have q21 := (Plot.app
                                                                                     (@legal_ieval_const q11.obj q7.obj q12 q16) q20 :); have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q21 :); have q23 := (Plot.app
                                                                                     (@Coherent.legal_prod _ (@Sig.coherent G K) q16) (Plot.app (Plot.asLegal q6 q16) q22) :); have q24 := (Plot.app q23 (Plot.app
                                                                                     (Plot.asLegal q10 q16) q21) :); have q25 := (Plot.app (@Layout.legal_port s G b K q15 q16) q24 :); have q28 := (fun (q26 : Obj.El q16.obj) =>
                                                                                     @HFinset.instUnionEl._proof_1 (claims s) ((Card.into (q13 (ieval q17 q26)) (L s)).g) ((Card.into (q18 q26) (R s)).g) :); have q30 := (@legal_auto _ _ _ q29
                                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) q16 :); have q31 := (Plot.app
                                                                                     (@Layout.legal_port s G b K q15 q16) (Plot.app (Plot.asLegal q6 q16) q22) :); have q32 := (Plot.app (Plot.app (@Card.legal_into s G b q16) q31) (Plot.app
                                                                                     (Plot.asLegal q14 q16) q20) :); have q33 := (@legal_auto _ _ _ (instAllLegalEl (sockets s)) (L s) q16 :); have q34 := (Plot.app (Plot.app
                                                                                     (@Card.legal_g s G b q16) q31) (Plot.app q32 q33) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) q30 q34 :);
                                                                                     have q36 := (@legal_auto _ _ _ (instAllLegalEl (sockets s)) (R s) q16 :); have q37 := (Plot.app (@Plot.app q16 _ _ _ _ _ _ _ (@Plot.app q16 _ _ _ _ _ _ _
                                                                                     (@Card.legal_into s G b q16) _ (@Plot.app q16 _ _ _ _ _ _ _ (@Layout.legal_port s G b K q15 q16) _ (Plot.app (Plot.asLegal q10 q16) q21))) _ q19) q36 :);
                                                                                     have q38 := (Plot.app (@Plot.app q16 _ _ _ _ _ _ _ (@Card.legal_g s G b q16) _ (@Plot.app q16 _ _ _ _ _ _ _ (@Layout.legal_port s G b K q15 q16) _
                                                                                     (Plot.app (Plot.asLegal q10 q16) q21))) q37 :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.1.2) q35 q38 :); have q40 := (Plot.app (Plot.app
                                                                                     (@Card.legal_mk s G b q16) q25) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q39) :); have q41 := (Plot.app (@legal_pair s G b K H q16) (Plot.app
                                                                                     (Plot.asLegal q6 q16) q22) :); have q42 := (Plot.app q41 (Plot.app (Plot.asLegal q10 q16) q21) :); have q43 := (Plot.app (Plot.app
                                                                                     (@Card.legal_x s G b q16) q31) (Plot.app q32 q33) :); have q44 := (Plot.app (Plot.app q42 q43) (@Plot.app q16 _ _ _ _ _ _ _ (@Plot.app q16 _ _ _ _ _ _ _
                                                                                     (@Card.legal_x s G b q16) _ (@Plot.app q16 _ _ _ _ _ _ _ (@Layout.legal_port s G b K q15 q16) _ (Plot.app (Plot.asLegal q10 q16) q21))) _ q37) :);
                                                                                     have q48 := (fun (q45 : Obj.El q16.obj) => have q46 := (@Card.ok s G b (q15.port (q4 (ieval q8 (ieval q12 (ieval q17 q45))))) (Card.into (q13
                                                                                     (ieval q17 q45)) (L s)) :); have q47 := (@Card.ok s G b (q15.port (q9 (ieval q12 (ieval q17 q45)))) (Card.into (q18 q45) (R s)) :);
                                                                                     (Budget.Ok.sup q46 q47 :) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q40 q44) q48 (@plot_proof q16 _ q48) :); have q55 := (fun
                                                                                     (q50 : Obj.El q16.obj) => have q51 := (@Card.good s G b (q15.port (q4 (ieval q8 (ieval q12 (ieval q17 q50))))) (Card.into (q13 (ieval q17 q50)) (L s)) :);
                                                                                     have q52 := (@Budget.Good.send _ _ _ _ _ _ (prod (q4 (ieval q8 (ieval q12 (ieval q17 q50)))) (q9 (ieval q12 (ieval q17 q50)))) _ q51 (inl (q4 (ieval q8
                                                                                     (ieval q12 (ieval q17 q50)))) (q9 (ieval q12 (ieval q17 q50)))) :); have q53 := (@Card.good s G b (q15.port (q9 (ieval q12 (ieval q17 q50)))) (Card.into
                                                                                     (q18 q50) (R s)) :); have q54 := (@Budget.Good.send _ _ _ _ _ _ (prod (q4 (ieval q8 (ieval q12 (ieval q17 q50)))) (q9 (ieval q12 (ieval q17 q50)))) _ q53
                                                                                     (inr (q4 (ieval q8 (ieval q12 (ieval q17 q50)))) (q9 (ieval q12 (ieval q17 q50)))) :); (Budget.Good.add q52 q54 :) :); (@Plot.app _ _ _ _ _ _ _ _ q49 q55
                                                                                     (@plot_proof q16 _ q55) :) :); (@plot_fun q11 (fun i => Ticket H (q9 (ieval q12 i))) (fun i x => Card b (q15.port (prod (q4 (ieval q8 (ieval q12 i))) (q9
                                                                                     (ieval q12 i))))) Card.space Card.space (fun i => Card.instLawSpace) (fun i x => Card.instLawSpace) (fun i F => let w := Card.into (q13 i) (L s);
                                                                                     let v := Card.into F (R s); { g := w.g ⊔ v.g, x := pair H w.x v.x, ok := q64 (q13 i) F, good := q73 (q13 i) F }) q57 :) :); (@plot_fun q7 (fun i =>
                                                                                     Ticket H (q4 (ieval q8 i))) (fun i x => Ticket H (q9 i) → Card b (q15.port (prod (q4 (ieval q8 i)) (q9 i)))) Card.space (Space.hom Card.space Card.space)
                                                                                     (fun i => Card.instLawSpace) (fun i x => instLawForallHom) (fun i E F => let w := Card.into E (L s); let v := Card.into F (R s);
                                                                                     { g := w.g ⊔ v.g, x := pair H w.x v.x, ok := q64 E F, good := q73 E F }) q75 :) :); (@plot_fun q2 (fun i => q5.Wire) (fun i x => Ticket H
                                                                                     (q4 i) → Ticket H x → Card b (q15.port (prod (q4 i) x))) (internalSpace Dyn) (Space.hom Card.space (Space.hom Card.space Card.space)) (fun i => q5.wireLaw)
                                                                                     (fun i x => instLawForallHom) (fun i {B} E F => let w := Card.into E (L s); let v := Card.into F (R s);
                                                                                     { g := w.g ⊔ v.g, x := pair H w.x v.x, ok := q64 E F, good := q73 E F }) q77 :) :);
                                                                                     (@plot_fun q1 (fun i => q5.Wire) (fun i x => {B : q5.Wire} → Ticket H x → Ticket H B → Card b (q15.port (prod x B))) (internalSpace Dyn)
                                                                                        (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.hom.{2, 2} Card.space (Space.hom.{2, 2} Card.space Card.space))) (fun i => q5.wireLaw) (fun i x =>
                                                                                        instLawForallHom) (fun i {A B} E F => let w := Card.into E (L s); let v := Card.into F (R s);
                                                                                        { g := w.g ⊔ v.g, x := pair H w.x v.x, ok := q64 E F, good := q73 E F }) q79 :))

variable (E : H.Ticket A) (F : H.Ticket B)

theorem pts_product (p : H.Point o (prod A B)) :
    p ∈ H.pts (H.product E F) o ↔ H.act (fst A B) p ∈ H.pts E o ∧ H.act (snd A B) p ∈ H.pts F o := by
  have g (k : Socket s) :
      H.Silent o (plug k ▷ (H.product E F).g) ↔
      H.Silent o (plug (k.comp (L s)) ▷ E.g) ∧ H.Silent o (plug (k.comp (R s)) ▷ F.g) := by
    simp [product,Card.into,← Op.mul_load]
  have eval {k} (w : H.Ready o k) :
      H.act (fst A B) (H.snap o (plug k ⋆ₑ (H.product E F).x)) =
        H.snap o (plug (k.comp (L s)) ⋆ₑ E.x) ∧
      H.act (snd A B) (H.snap o (plug k ⋆ₑ (H.product E F).x)) =
        H.snap o (plug (k.comp (R s)) ⋆ₑ F.x) := by
    have h := w.plays.live (H.product E F).good
    rw [h.act,h.act,← H.plug_send,← H.plug_send]
    simp [product,Card.into,← Op.mul_act]
  constructor
  · intro m
    obtain ⟨k,w,h,rfl⟩ := mem_pts.mp m
    rw [(eval w).1,(eval w).2]
    exact ⟨plays_mem E (w.comp _).plays ((g k).mp h).1,
      plays_mem F (w.comp _).plays ((g k).mp h).2⟩
  · rintro ⟨l,r⟩
    obtain ⟨i,ni,wi,hi,ei⟩ := owned l 0
    obtain ⟨j,nj,wj,hj,ej⟩ := owned r 1
    have n : i ≠ j := by intro e; rw [e,nj] at ni; exact one_ne_zero ni
    obtain ⟨k,w,kl,kr⟩ := wi.pair wj (Owner.apart n)
    refine mem_pts.mpr ⟨k,w,(g k).mpr ?_,Point.prod_ext ?_ ?_⟩
    · rw [kl,kr]; exact ⟨hi,hj⟩
    · rw [(eval w).1,kl,ei]
    · rw [(eval w).2,kr,ej]

namespace Band

variable {H}
variable (U : H.Band A) (V : H.Band B)

def prod : H.Band (Knobs.prod A B) :=
  byTop (fun p => H.act (fst A B) p ∈ U.pts ⊤ ∧ H.act (snd A B) p ∈ V.pts ⊤)

theorem prod_band : (H.band E).prod (H.band F) = H.band (H.product E F) :=
  byTop_eq (H.pts_product E F)

theorem pts_prod (p : H.Point o (Knobs.prod A B)) :
    p ∈ (U.prod V).pts o ↔ H.act (fst A B) p ∈ U.pts o ∧ H.act (snd A B) p ∈ V.pts o := by
  obtain ⟨E,rfl⟩ := U.rep; obtain ⟨F,rfl⟩ := V.rep
  rw [prod_band]; exact H.pts_product E F p

theorem legal_prod : Legal (@prod _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → K.Wire), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Band H (x i)), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → Band H (x_1 i)), Plot x_3 → Plot fun i => prod (x_2 i)
    (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I A hA B hB U hU V hV => (?_ : Plot fun i => prod (U i) (V i))
  obtain ⟨E,_,rfl⟩ := present hU.asLegal
  obtain ⟨F,_,rfl⟩ := present hV.asLegal
  simp only [prod_band]; exact Plot.app (Plot.app (legal_band I) (Plot.app (Plot.app (Coherent.legal_prod I) hA) hB)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_product H I) hA) hB) (Plot.app (‹Legal E› I) (plot_id I))) (Plot.app
    (‹Legal F› I) (plot_id I)))
