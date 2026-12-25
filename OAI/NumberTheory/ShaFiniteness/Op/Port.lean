-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Op.Basic
public import OAI.NumberTheory.RankCircuits.Pas.Cabin

/-!
# Spectator port actions

A port is a Cartesian factor of the spectator set presented as a get/put lens.
Matrix inflation on such a factor preserves cost and relative rank exactly, and
intertwines pure matrix actions on any orthogonal port.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.RankCircuits.Pas

variable {S A B C : Obj.{0}} {x : HP S A} {y : HP S B}

lemma hpOrth.inside (h : hpOrth x y) (z : HP C S) : hpOrth (hpSub z x) (hpSub z y) := by
  (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B}, Port.Orth x y → ∀ {C : Type} (z : Port C S), Port.Orth (Port.sub z x) (Port.sub z y) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q48 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty C) A) B
      have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q65 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q63 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) => have q62 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q61 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run i))) (q7
        (q12.run (q18.run i)))) (q20 : Rep q18.stage y q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q23
        (@Rep.reidx _ _ _ x q13 q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q25 :);
        have q60 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), Port.Orth (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q58 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q27.stage C q29) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ q29 (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run
        (q27.run i)))) q31 (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q57 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Port
        (q29 (q34.run i)) (q2 (q12.run (q18.run (q27.run (q34.run i)))))) (q36 : Rep q34.stage z q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q27) q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ C _ (fun i => q29 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q30 q34) :); have q39 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) q34 :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run i))))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run i))))) q40 q37 :);
        have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) q34 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run i))))) q38 q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run i))))) q43 q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP C S) _ z _ q35 q44 q36 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run (q27.run (q34.run i)))) q45 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q13 q14 q18) q27) q34) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 C S A z x) _ q46 :); have q49 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type)
        (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP C A) q48 (hpSub z x) (fun i => ⟨⟨⟨PUnit.unit, q29 (q34.run i)⟩, q5 (q12.run (q18.run (q27.run (q34.run i))))⟩, q7 (q12.run (q18.run (q27.run (q34.run i))))⟩) (fun i => Port.sub (q35 i) (q13 (q18.run
        (q27.run (q34.run i))))) q41 q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 C S B z y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ (@Transfer.Prog.models_push _ _ _ _ _ z _ q35
        (@Transfer.Prog.models_push _ _ _ q4 _ B _ _ q43 q37) q36) (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q19 q20 q27) q34)) :); have q51 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP C B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP C A) q48
        (hpSub z x)) (hpSub z y) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q34.run i)⟩, q5 (q12.run (q18.run (q27.run (q34.run i))))⟩, q7 (q12.run (q18.run (q27.run (q34.run i))))⟩, Port.sub (q35 i) (q13 (q18.run (q27.run (q34.run i))))⟩) (fun i =>
        Port.sub (q35 i) (q19 (q27.run (q34.run i)))) q49 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q28 (q34.run q53)) (q29
        (q34.run q53)) (q35 q53) :); have q56 := (Transfer.finish (hpOrth (hpSub z x) (hpSub z y)) _ q52 q55 :); (Transfer.doneBase q34.stage _ q56 :) :); (Transfer.discharge _ _ (HP C S) _ _ q33 q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q58 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q60 :) :); (Transfer.discharge _ _ (HP S B) _ _ q17 q61 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q11 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q67 :)
      exact Transfer.doneClose _ _ q69); clear S A B C x y inside h z; intro S A B x y h C z); exact h.inside _

lemma hpOrth.pair {z : HP S C} (hx : hpOrth z x) (hy : hpOrth z y) (h : hpOrth x y) :
    hpOrth z (hpPair x y h) := by
  (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B} (h : Port.Orth x y) {C : Type} {z : Port S C}, Port.Orth z x → Port.Orth z y → Port.Orth z (Port.pair x y (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, S⟩, A⟩, B⟩, x⟩, y⟩, h⟩)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q90 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q88 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) => have q87 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q86 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run i))) (q7
        (q12.run (q18.run i)))) (q20 : Rep q18.stage y q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q23
        (@Rep.reidx _ _ _ x q13 q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q25 :);
        have q85 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), Port.Orth (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run
        (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q83 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q27.stage C q29) => have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ C _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q32 :); have q82 := (fun (q34 : Reidx q27.stage) (q35 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run (q27.run
        (q34.run i))))) (q29 (q34.run i))) (q36 : Rep q34.stage z q35) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) q34 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) q34 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ C _ (fun i => q29 (q34.run i)) q39 (Rep.reidx q30 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run i))))) q40 q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S C) _ z _ q35 q41 q36 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run (q27.run
        (q34.run i)))) q42 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q27) q34) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q43 :); have q49 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q8 q12) q18) q27) q34 :); have q81 := (fun (q45 : Reidx q34.stage) (q46 : ∀ (i : ShelfModel.Sample), Port.Orth (q35 (q45.run i)) (q13 (q18.run (q27.run (q34.run (q45.run i)))))) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run (q45.run i)))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ S _ q38 q45) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q29 (q34.run (q45.run i))) q47 (Rep.reidx (Rep.reidx q30 q34) q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7
        (q12.run (q18.run (q27.run (q34.run (q45.run i)))))) q48 (Rep.reidx q49 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S C) _ z _ (fun i => q35 (q45.run i)) q50
        (@Rep.reidx _ _ _ z q35 q36 q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q19 (q27.run (q34.run (q45.run i)))) q51 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q19 q20 q27) q34) q45) :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q52 :); have q68 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q13 q14 q18) q27) q34) q45 :); have q80 := (fun (q54 : Reidx q45.stage) (q55 : ∀ (i : ShelfModel.Sample), Port.Orth (q35 (q45.run (q54.run i))) (q19 (q27.run (q34.run (q45.run (q54.run i)))))) =>
        have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q34) q45) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i)))))))
        (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ q38 q45) q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q29 (q34.run (q45.run (q54.run i)))) q57 q56 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ A _
        (@Rep.reidx _ q4 _ A _ q37 q45) q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))) q59 (Rep.reidx (Rep.reidx q49 q45) q54) :);
        have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj A B) _ (fun i => q5 (q12.run (q18.run (q27.run (q34.run (q45.run
        (q54.run i)))))) × q7 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))) q58 q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S C) _ z _ (fun i => q35 (q45.run (q54.run i))) q62
        (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q35 q36 q45) q54) :); have q65 := (fun (q64 : ShelfModel.Sample) => q28 (q34.run (q45.run (q54.run q64))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5
        (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))) q57 (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q37 q45) q54) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run
        (q27.run (q34.run (q45.run (q54.run i))))))) q66 (Rep.reidx (Rep.reidx q49 q45) q54) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run (q27.run (q34.run (q45.run
        (q54.run i)))))) q67 (Rep.reidx q68 q54) :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q19 q20 q27) q34) q45) q54 :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q19 (q27.run (q34.run (q45.run (q54.run i))))) q69 q70 :); have q72 := (@Transfer.Prog.models_assumeProof q54.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth x y) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) B) x) y) h
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q13
        (q18.run (q27.run (q34.run (q45.run (q54.run i)))))⟩, q19 (q27.run (q34.run (q45.run (q54.run i))))⟩) q65 q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ h) _ q72 :);
        have q74 := (@Transfer.Prog.models_push q54.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S (ProdObj A B)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S C) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) C) (ProdObj A B)) z) (hpPair x y h) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q29 (q34.run (q45.run
        (q54.run i)))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i)))))) × q7 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q35 (q45.run (q54.run i))⟩) (fun i => Port.pair (q13 (q18.run (q27.run (q34.run
        (q45.run (q54.run i)))))) (q19 (q27.run (q34.run (q45.run (q54.run i))))) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q5 (q12.run (q18.run (q27.run (q34.run (q45.run
        (q54.run i))))))⟩, q7 (q12.run (q18.run (q27.run (q34.run (q45.run (q54.run i))))))⟩, q13 (q18.run (q27.run (q34.run (q45.run (q54.run i)))))⟩, q19 (q27.run (q34.run (q45.run (q54.run i))))⟩, q28 (q34.run (q45.run
        (q54.run i)))⟩)) q63 q73 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q74 :); have q78 := (fun (q76 : ShelfModel.Sample) => q0 (q28 (q34.run (q45.run (q54.run q76)))) (q46 (q54.run q76))
        (q55 q76) :); have q79 := (Transfer.finish (hpOrth z (hpPair x y h)) _ q75 q78 :); (Transfer.doneBase q54.stage _ q79 :) :); (Transfer.dischargeProof _ _ _ hy _ q53 q80 :) :); (Transfer.dischargeProof _ _ _ hx _ q44 q81 :) :);
        (Transfer.discharge _ _ (HP S C) _ _ q33 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q83 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q85 :) :); (Transfer.discharge _ _
        (HP S B) _ _ q17 q86 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); clear S A B C x y pair z hx hy h; intro S A B x y h C z hx hy); exact hx.pair hy _

lemma hpFst_orth_snd : hpOrth (S := A ×ᵢ B) hpFst hpSnd := by
  (suffices q0 : ∀ {A B : Type}, Port.Orth (S := A × B) Port.fst Port.snd from (by
      set_option backward.isDefEq.respectTransparency false in
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 B q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ B _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj A B) _ (fun i => q2 i × q4 i)
        (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2 q9 q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ B _ q4 q10 q5 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 A B) _ q7 :); have q13 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        Port ρ.1.1.2 ρ.1.2) (HP (ProdObj A B) A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj A B)) A) B) hpFst (fun i => ⟨⟨⟨PUnit.unit, q2 i × q4 i⟩, q2 i⟩, q4 i⟩) (fun i => Port.fst) q11 q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 A B) _ q7 :); have q15 := (@Transfer.Prog.models_push q1 ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2)
        (HP (ProdObj A B) B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP (ProdObj A B) A) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
        (ProdObj A B)) A) B) hpFst) hpSnd (fun i => ⟨⟨⟨⟨PUnit.unit, q2 i × q4 i⟩, q2 i⟩, q4 i⟩, Port.fst⟩) (fun i => Port.snd) q13 q14 :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q15 :); have q18 := (fun
        (q17 : ShelfModel.Sample) => @q0 (q2 q17) (q4 q17) :); have q19 := (Transfer.finish (hpOrth (S := ProdObj A B) hpFst hpSnd) _ q16 q18 :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
      exact Transfer.doneClose _ _ q24); clear A B hpFst_orth_snd; intro A B); exact Port.fst_orth_snd

@[simp] lemma hpPair_fst (h : hpOrth x y) : hpSub (hpPair x y h) hpFst = x := by
  (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B} (h : Port.Orth x y), Port.sub (Port.pair x y (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, S⟩, A⟩, B⟩, x⟩, y⟩, h⟩)) Port.fst = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q29 := ProdObj A B
      let q42 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q29) A
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q55 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q53 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) => have q52 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q51 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run i))) (q7
        (q12.run (q18.run i)))) (q20 : Rep q18.stage y q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q23
        (@Rep.reidx _ _ _ x q13 q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q25 :);
        have q50 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), Port.Orth (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run
        (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run i)))) q31 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q12) q18) q27) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q5 (q12.run (q18.run (q27.run i))) × q7
        (q12.run (q18.run (q27.run i)))) q30 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q27) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run
        (q27.run i))) q37 (Rep.reidx (@Rep.reidx _ _ _ x q13 q14 q18) q27) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q19 (q27.run i)) q38 (Rep.reidx q20 q27) :);
        have q40 := (@Transfer.Prog.models_assumeProof q27.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth x y) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) B) x) y) h
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19 (q27.run i)⟩) q28 q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ h) _ q40 :); have q43 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q29) q42
        (hpPair x y h) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i))) × q7 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩) (fun i => Port.pair (q13 (q18.run
        (q27.run i))) (q19 (q27.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19
        (q27.run i)⟩, q28 i⟩)) q35 q41 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpFst._proof_1 A B) _ q32 :); have q45 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q29 A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S q29) q42 (hpPair x y h)) hpFst (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i))) × q7 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, Port.pair (q13
        (q18.run (q27.run i))) (q19 (q27.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19
        (q27.run i)⟩, q28 i⟩)⟩) (fun i => Port.fst) q43 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S q29 A (hpPair x y h) hpFst) _ q45 :); have q47 := (Transfer.tr_eq _ _ (hpSub (hpPair x y h) hpFst) _ _ _ q46
        (Rep.reidx (@Rep.reidx _ _ _ x q13 q14 q18) q27) :); have q49 := (Transfer.finish _ _ q47 (fun (q48 : ShelfModel.Sample) => q0 (q28 q48)) :); (Transfer.doneBase q27.stage _ q49 :) :);
        (Transfer.dischargeProof _ _ _ h _ q26 q50 :) :); (Transfer.discharge _ _ (HP S B) _ _ q17 q51 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); clear S A B x y hpPair_fst h; intro S A B x y h); exact x.pair_sub_fst ..

@[simp] lemma hpPair_snd (h : hpOrth x y) : hpSub (hpPair x y h) hpSnd = y := by
  (suffices q0 : ∀ {S A B : Type} {x : Port S A} {y : Port S B} (h : Port.Orth x y), Port.sub (Port.pair x y (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, S⟩, A⟩, B⟩, x⟩, y⟩, h⟩)) Port.snd = y from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q29 := ProdObj A B
      let q42 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) q29) B
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q55 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q9 q6 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :);
        have q53 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) => have q52 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q5 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q51 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q2 (q12.run (q18.run i))) (q7
        (q12.run (q18.run i)))) (q20 : Rep q18.stage y q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q3 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q23
        (@Rep.reidx _ _ _ x q13 q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ q19 q24 q20 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q25 :);
        have q50 := (fun (q27 : Reidx q18.stage) (q28 : ∀ (i : ShelfModel.Sample), Port.Orth (q13 (q18.run (q27.run i))) (q19 (q27.run i))) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run
        (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q18) q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i))))
        (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run i)))) q31 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q12) q18) q27) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q29 _ (fun i => q5 (q12.run (q18.run (q27.run i))) × q7
        (q12.run (q18.run (q27.run i)))) q30 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run i)))) q34 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q27) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q12.run (q18.run (q27.run i)))) q30 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q7 (q12.run (q18.run (q27.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q27) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run
        (q27.run i))) q37 (Rep.reidx (@Rep.reidx _ _ _ x q13 q14 q18) q27) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) _ y _ (fun i => q19 (q27.run i)) q38 (Rep.reidx q20 q27) :);
        have q40 := (@Transfer.Prog.models_assumeProof q27.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) × Port ρ.1.1.1.2 ρ.1.2) (fun ρ => Port.Orth ρ.1.2 ρ.2) (hpOrth x y) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.1.2 ρ.1.2) (HP S B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) B) x) y) h
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19 (q27.run i)⟩) q28 q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (hpPair._proof_2 _ _ h) _ q40 :); have q43 := (@Transfer.Prog.models_push q27.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S q29) q42
        (hpPair x y h) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i))) × q7 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩) (fun i => Port.pair (q13 (q18.run
        (q27.run i))) (q19 (q27.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19
        (q27.run i)⟩, q28 i⟩)) q35 q41 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 A B) _ q32 :); have q45 := (@Transfer.Prog.models_push q27.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q29 B) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2)
        (HP S q29) q42 (hpPair x y h)) hpSnd (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i))) × q7 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, Port.pair (q13
        (q18.run (q27.run i))) (q19 (q27.run i)) (hpPair._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q27.run i)))⟩, q5 (q12.run (q18.run (q27.run i)))⟩, q7 (q12.run (q18.run (q27.run i)))⟩, q13 (q18.run (q27.run i))⟩, q19
        (q27.run i)⟩, q28 i⟩)⟩) (fun i => Port.snd) q43 q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S q29 B (hpPair x y h) hpSnd) _ q45 :); have q47 := (Transfer.tr_eq _ _ (hpSub (hpPair x y h) hpSnd) _ _ _ q46
        (Rep.reidx q20 q27) :); have q49 := (Transfer.finish _ _ q47 (fun (q48 : ShelfModel.Sample) => q0 (q28 q48)) :); (Transfer.doneBase q27.stage _ q49 :) :); (Transfer.dischargeProof _ _ _ h _ q26 q50 :) :); (Transfer.discharge _ _
        (HP S B) _ _ q17 q51 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
        (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); clear S A B x y hpPair_snd h; intro S A B x y h); exact x.pair_sub_snd ..

lemma hpSub_assoc (x : HP S A) (y : HP A B) (z : HP B C) :
    hpSub (hpSub x y) z = hpSub x (hpSub y z) := by (suffices q0 : ∀ {S C B A : Type} (x : Port S A) (y : Port A B) (z : Port B C), Port.sub (Port.sub x y) z = Port.sub x (Port.sub y z) from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q4 := GermKit.U.standard Type
                                                        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2
                                                          (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 C q5) => have q62 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 B q7) =>
                                                          have q60 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 A q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q9 q11 q10 :);
                                                          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q12 :); have q59 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Port (q2 (q14.run i)) (q9
                                                          (q14.run i))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q9 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
                                                          (Rep.reidx q10 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q14.run i)) q17 (Rep.reidx q8 q14) :);
                                                          have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q18 :); have q58 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Port (q9 (q14.run
                                                          (q20.run i))) (q7 (q14.run (q20.run i)))) (q22 : Rep q20.stage y q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q14.run (q20.run i)))
                                                          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx q8 q14) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q5 (q14.run
                                                          (q20.run i))) q23 (Rep.reidx (Rep.reidx q6 q14) q20) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q24 :); have q57 := (fun (q26 : Reidx q20.stage)
                                                          (q27 : (i : ShelfModel.Sample) → Port (q7 (q14.run (q20.run (q26.run i)))) (q5 (q14.run (q20.run (q26.run i))))) (q28 : Rep q26.stage z q27) =>
                                                          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q14.run (q20.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q3 q14) q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q14.run (q20.run (q26.run i)))) q29 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q8 q14) q20) q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q5 (q14.run (q20.run (q26.run i)))) q30 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q6 q14) q20) q26) :); have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q14) q20) q26 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q9
                                                          (q14.run (q20.run (q26.run i)))) q29 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q14.run (q20.run (q26.run i)))) q33 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q8 q14) q20) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q15 (q20.run (q26.run i))) q34 (@Rep.reidx _ _ _ x _
                                                          (@Rep.reidx _ _ _ x q15 q16 q20) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q21 (q26.run i)) q35
                                                          (@Rep.reidx _ _ _ y q21 q22 q26) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A B x y) _ q36 :); have q38 := (@Transfer.Prog.models_push q26.stage
                                                          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S B) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) B) C) (hpSub x y) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                          (q14.run (q20.run (q26.run i)))⟩, q7 (q14.run (q20.run (q26.run i)))⟩, q5 (q14.run (q20.run (q26.run i)))⟩) (fun i => Port.sub (q15 (q20.run (q26.run i))) (q21
                                                          (q26.run i))) q31 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP B C) _ z _ q27 q38 q28 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@hpSub._proof_1 S B C (hpSub x y) z) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q9 (q14.run (q20.run (q26.run i))))
                                                          (@Transfer.Prog.models_empty q26.stage) q32 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q7 (q14.run (q20.run (q26.run i)))) q41 (Rep.reidx
                                                          (Rep.reidx (Rep.reidx q8 q14) q20) q26) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q5 (q14.run (q20.run (q26.run i)))) q42 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q6 q14) q20) q26) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q21 (q26.run i)) q43 (Rep.reidx q22 q26) :);
                                                          have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP B C) _ z _ q27 q44 q28 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
                                                          (@hpSub._proof_1 A B C y z) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ C _ (fun i => q5 (q14.run (q20.run (q26.run i)))) q33 (Rep.reidx (Rep.reidx
                                                          (Rep.reidx q6 q14) q20) q26) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q15 (q20.run (q26.run i))) q47 (Rep.reidx
                                                          (@Rep.reidx _ _ _ x q15 q16 q20) q26) :); have q49 := (@Transfer.Prog.models_push q26.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Port ρ.1.1.2 ρ.1.2) (fun ρ =>
                                                          Port ρ.1.1.2 ρ.1.2) (HP A C) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) (Transfer.Prog.push
                                                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                          Type) q4 Transfer.Prog.empty S) A) C) x) (hpSub y z) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q20.run (q26.run i)))⟩, q9 (q14.run (q20.run (q26.run i)))⟩, q5 (q14.run (q20.run
                                                          (q26.run i)))⟩, q15 (q20.run (q26.run i))⟩) (fun i => Port.sub (q21 (q26.run i)) (q27 i)) q48 q46 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A C x
                                                          (hpSub y z)) _ q49 :); have q51 := (Transfer.tr_eq _ _ (hpSub (hpSub x y) z) (hpSub x (hpSub y z)) _ _ q40 q50 :); have q55 := (fun (q52 : ShelfModel.Sample) => let q53 := (q14.run
                                                          (q20.run (q26.run q52)) :); (@q0 (q2 q53) (q5 q53) (q7 q53) (q9 q53) (q15 (q20.run (q26.run q52))) (q21 (q26.run q52)) (q27 q52) :) :); (Transfer.doneBase q26.stage _
                                                          (Transfer.finish _ _ q51 q55) :) :); (Transfer.discharge _ _ (HP B C) _ _ q25 q57 :) :); (Transfer.discharge _ _ (HP A B) _ _ q19 q58 :) :); (Transfer.discharge _ _
                                                          (HP S A) _ _ q13 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                                          (Type 1) Type) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q64 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q66 :)
                                                        exact Transfer.doneClose _ _ q68); clear S A B C hpSub_assoc x y z; intro S C B A x y z); rfl


def hpInflate {R : Type*} [Zero R] (x : HP S A) (M : HMatrix A A R) :
    HMatrix S S R := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port (delta% (delta% ρ.1).2) (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) R) (fun ρ => Matrix
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) R) (fun ρ => Port.infM (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port
      (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) R) (HMatrix A A R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port (delta% (delta% ρ.1).2) (delta% ρ.2))
      (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) M) (HMatrix S S R) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1
                          have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q28 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
                            have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q27 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
                            have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :);
                            have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                            Matrix ρ.1.2 ρ.2 R) _ _ q13 :); have q25 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Matrix (q4 (q9.run (q15.run i))) (q4 (q9.run (q15.run i))) R) (q17 : Rep q15.stage M q16) =>
                            have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                            have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :); have q20 := (Transfer.Prog.models_push _
                            (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q15.run i)) q19 (@Rep.reidx _ _ _ x q10 q11 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 R)
                            (HMatrix A A R) _ M _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q9) q15) :);
                            have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 R) _ _ q22 :); have q24 := (@Transfer.Prog.fits q15.stage
                            ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 R) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 R) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
                            ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 R) (HMatrix A A R) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A)
                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) M) (HMatrix S S R)
                            (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩, q16 i⟩) q21 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _
                            (HMatrix A A R) _ _ q14 q25 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q28 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :)
                          exact Transfer.doneClose _ _ q32))

end OAI.NumberTheory.RankCircuits.Pas

namespace OAI.NumberTheory.RankCircuits.Pas.Port

open Matrix

variable {S A K : Type*} (x : Port S A)

lemma card_get (p : A → Prop) :
    Nat.card {s // p (x.get s)} * Nat.card A = Nat.card {a // p a} * Nat.card S := by
  let e : {s // p (x.get s)} × A ≃ {a // p a} × S :=
    { toFun := fun (⟨s, hs⟩, a) => (⟨x.get s, hs⟩, x.put s a)
      invFun := fun (⟨a, ha⟩, s) => (⟨x.put s a, by simpa⟩, x.get s)
      left_inv := by rintro ⟨⟨_, _⟩, _⟩; simp
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; simp }
  simpa only [Nat.card_prod] using Nat.card_congr e


open Matrix.TransvectionStruct in
lemma rank_infM [Field K] [Fintype S] [Fintype A] (M : Matrix A A K) :
    (x.infM M).rank * Nat.card A = M.rank * Nat.card S := by
  classical
  obtain ⟨l, r, d, e⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (l.map toMatrix).prod.det := by simp
  have hd' (l : List (Matrix.TransvectionStruct A K)) :
      IsUnit (x.infM (l.map toMatrix).prod).det :=
    (isUnit_iff_isUnit_det _).mp (((isUnit_iff_isUnit_det _).mpr (hd l)).map x.infHom)
  rw [e, infM_mul, infM_mul, rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r), rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l),
    show x.infM (diagonal d) = diagonal (fun s => d (x.get s)) from x.vary_diagonal (fun _ => d),
    rank_diagonal, rank_diagonal]
  simpa only [Nat.card_eq_fintype_card] using x.card_get (d · ≠ 0)

lemma all_infM_iff [Zero K] [Nonempty S] (p : K → Prop) (hp : p 0) (M : Matrix A A K) :
    (∀ i j, p (x.infM M i j)) ↔ ∀ i j, p (M i j) := by
  constructor
  · intro h i j
    obtain ⟨s, rfl⟩ := x.surject i
    simpa only [infM, vary_put] using h s (x.put s j)
  · intro h i j
    classical
    simp only [infM, vary, of_apply]
    split
    · apply h
    · exact hp

end OAI.NumberTheory.RankCircuits.Pas.Port

namespace OAI.NumberTheory.ShaFiniteness.Op

variable {S A B : Obj.{0}} {K G : Type} [Field K] {n : ℕˢ} (x : HP S A)

def inflate (M : Op A K G) : Op S K G := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port (delta% (delta% ρ.1).2) (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (fun ρ =>
  Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (MonoidAlgebra K G)) (fun ρ => Port.infM (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port (delta% (delta% ρ.1).2) (delta% ρ.2)) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) M) (opObj S K G) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1
                                              have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                (GermKit.U.standard Type) _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q27 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q26 := (fun (q9 : Reidx q1)
                                                (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
                                                (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4
                                                (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q13 :); have q25 := (fun (q15 : Reidx q9.stage)
                                                (q16 : (i : ShelfModel.Sample) → Matrix (q4 (q9.run (q15.run i))) (q4 (q9.run (q15.run i))) (MonoidAlgebra K G)) (q17 : Rep q15.stage M q16) => have q18 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :);
                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q9) q15) :);
                                                have q20 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q15.run i)) q19 (@Rep.reidx _ _ _ x q10 q11 q15) :); have q21 := (Transfer.Prog.models_push _
                                                (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj A K G) _ M _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2
                                                (q9.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q3 q9) q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q22 :);
                                                have q24 := (@Transfer.Prog.fits q15.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
                                                (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))
                                                (opObj A K G) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) M) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run
                                                (q15.run i))⟩, q4 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩, q16 i⟩) q21 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (opObj A K G) _ _ q14 q25 :) :);
                                                (Transfer.discharge _ _ (HP S A) _ _ q8 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q29 :)
                                              exact Transfer.doneClose _ _ q31))

lemma inflate_subport (y : HP A B) (M : Op B K G) :
    inflate (hpSub x y) M = inflate x (inflate y M) := by
  (suffices q0 : ∀ {S B A : Type} (x : Port S A) (y : Port A B) (M : Matrix B B (MonoidAlgebra K G)), Port.infM (Port.sub x y) M = Port.infM x (Port.infM y M) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q27 := opObj B K G
      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) B
      have q59 := fun (q28 : ShelfModel.Stage) => have q57 := (fun (q29 : ShelfModel.Sample → Type) (q30 : Rep q28 S q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q29 (@Transfer.Prog.models_empty q28) q30 :);
        have q55 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q28 B q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q34 :); have q54 := (fun (q36 : Reidx q28) (q37 : (i : ShelfModel.Sample) → Port (q29 (q36.run i)) (q31 (q36.run i))) (q38 : Rep q36.stage (hpSub x y) q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q31 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q32 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q31 (q36.run i)) q39 (Rep.reidx q32 q36) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q40 :); have q53 := (fun (q42 : Reidx q36.stage) (q43 : (i : ShelfModel.Sample) → Matrix (q31 (q36.run (q42.run i))) (q31 (q36.run
        (q42.run i))) (MonoidAlgebra K G)) (q44 : Rep q42.stage M q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q29 (q36.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx
        (Rep.reidx q30 q36) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q31 (q36.run (q42.run i))) q45 (Rep.reidx (Rep.reidx q32 q36) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S B) _ (hpSub x y) _ (fun i => q37 (q42.run i)) q46 (@Rep.reidx _ _ _ _ q37 q38 q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 _ M _ q43 q47 q44 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q29 (q36.run (q42.run i))) q45 (Rep.reidx (Rep.reidx q30 q36) q42) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q49 :); have q52 := (@Transfer.Prog.fits q42.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S B) q51 (hpSub x y)) M) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q29 (q36.run (q42.run i))⟩, q31 (q36.run (q42.run i))⟩, q37 (q42.run i)⟩, q43 i⟩) q48 q50 :);
        (Transfer.doneBase q42.stage _ q52 :) :); (Transfer.discharge _ _ q27 _ _ q41 q53 :) :); (Transfer.discharge _ _ (HP S B) _ _ q35 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q55 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q57 :)
      let q87 := opObj A K G
      let q94 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q102 := fun (q70 : ShelfModel.Stage) => have q100 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 S q71) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q71 (@Transfer.Prog.models_empty q70) q72 :);
        have q98 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q70 A q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q73 q75 q74 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q76 :); have q97 := (fun (q78 : Reidx q70) (q79 : (i : ShelfModel.Sample) → Port (q71 (q78.run i)) (q73 (q78.run i))) (q80 : Rep q78.stage x q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q73 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q74 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q73 (q78.run i)) q81 (Rep.reidx q74 q78) :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q82 :); have q96 := (fun (q84 : Reidx q78.stage) (q85 : (i : ShelfModel.Sample) → Matrix (q73 (q78.run (q84.run i))) (q73 (q78.run
        (q84.run i))) (MonoidAlgebra K G)) (q86 : Rep q84.stage (inflate y M) q85) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q78.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx
        (Rep.reidx q72 q78) q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q73 (q78.run (q84.run i))) q88 (Rep.reidx (Rep.reidx q74 q78) q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q79 (q84.run i)) q89 (@Rep.reidx _ _ _ x q79 q80 q84) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q87 _ (inflate y M) _ q85 q90 q86 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q78.run (q84.run i))) q88 (Rep.reidx (Rep.reidx q72 q78) q84) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q92 :); have q95 := (@Transfer.Prog.fits q84.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q87 q94 (inflate y M)) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q71 (q78.run (q84.run i))⟩, q73 (q78.run (q84.run i))⟩, q79 (q84.run i)⟩, q85 i⟩) q91 q93 :); (Transfer.doneBase q84.stage _ q95 :) :); (Transfer.discharge _ _ q87 _ _ q83 q96 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q77 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q100 :)
      have q133 := fun (q103 : ShelfModel.Stage) => have q131 := (fun (q104 : ShelfModel.Sample → Type) (q105 : Rep q103 A q104) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q104
        (@Transfer.Prog.models_empty q103) q105 :); have q129 := (fun (q106 : ShelfModel.Sample → Type) (q107 : Rep q103 B q106) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ q106 q108 q107 :);
        have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q109 :); have q128 := (fun (q111 : Reidx q103) (q112 : (i : ShelfModel.Sample) → Port (q104 (q111.run i)) (q106 (q111.run i)))
        (q113 : Rep q111.stage y q112) => have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q106 (q111.run i)) (@Transfer.Prog.models_empty q111.stage) (Rep.reidx q107 q111) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q106 (q111.run i)) q114 (Rep.reidx q107 q111) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q115 :);
        have q127 := (fun (q117 : Reidx q111.stage) (q118 : (i : ShelfModel.Sample) → Matrix (q106 (q111.run (q117.run i))) (q106 (q111.run (q117.run i))) (MonoidAlgebra K G)) (q119 : Rep q117.stage M q118) =>
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q104 (q111.run (q117.run i))) (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q105 q111) q117) :); have q121 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ B _ (fun i => q106 (q111.run (q117.run i))) q120 (Rep.reidx (Rep.reidx q107 q111) q117) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP A B) _ y _ (fun i => q112 (q117.run i)) q121
        (@Rep.reidx _ _ _ y q112 q113 q117) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 _ M _ q118 q122 q119 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q104 (q111.run (q117.run i))) q120 (Rep.reidx (Rep.reidx q105 q111) q117) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q124 :);
        have q126 := (@Transfer.Prog.fits q117.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ =>
        Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Port ρ.1.2 ρ.2) (HP A B) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) B) y) M) q87 (fun i => ⟨⟨⟨⟨PUnit.unit, q104 (q111.run
        (q117.run i))⟩, q106 (q111.run (q117.run i))⟩, q112 (q117.run i)⟩, q118 i⟩) q123 q125 :); (Transfer.doneBase q117.stage _ q126 :) :); (Transfer.discharge _ _ q27 _ _ q116 q127 :) :); (Transfer.discharge _ _
        (HP A B) _ _ q110 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103 (Type 1) Type) q131 :)
      have q157 := fun (q1 : ShelfModel.Stage) => have q155 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q153 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 B q5) => have q151 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 A q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q7 q9 q8 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q150 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Port (q2 (q12.run i)) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q5 (q12.run i)) q15 (Rep.reidx q6 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q16 :); have q149 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Port (q7 (q12.run (q18.run i)))
        (q5 (q12.run (q18.run i)))) (q20 : Rep q18.stage y q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
        (Rep.reidx q6 q12) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q6 q12) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q22 :); have q148 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → Matrix (q5 (q12.run (q18.run (q24.run i)))) (q5 (q12.run (q18.run (q24.run i)))) (MonoidAlgebra K G))
        (q26 : Rep q24.stage M q25) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q12.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q12) q18) q24) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q24.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q24) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run (q18.run (q24.run i)))) q60 (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q24) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q24.run i)))) q62 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q24) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q13 (q18.run
        (q24.run i))) q63 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q24) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP A B) _ y _ (fun i => q19 (q24.run i)) q64
        (@Rep.reidx _ _ _ y q19 q20 q24) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 S A B x y) _ q65 :); have q67 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S B) q51 (hpSub x y) (fun i => ⟨⟨PUnit.unit, q2 (q12.run (q18.run (q24.run i)))⟩, q5 (q12.run (q18.run (q24.run i)))⟩) (fun i => Port.sub (q13 (q18.run (q24.run i))) (q19 (q24.run i))) q61 q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 _ M _ q25 q67 q26 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q59) _ q68 :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run (q18.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q12) q18) q24) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q5 (q12.run (q18.run (q24.run i)))) q134 (Rep.reidx (Rep.reidx (Rep.reidx q6 q12) q18) q24) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP A B) _ y _ (fun i => q19 (q24.run i)) q135 (Rep.reidx q20 q24) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q27 _ M _ q25 q136 q26 :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q133) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q13 (q18.run (q24.run i))) q62
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q13 q14 q18) q24) :); have q140 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) q87 q94 (inflate y M) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run (q18.run (q24.run i)))⟩, q7 (q12.run (q18.run (q24.run i)))⟩, q13 (q18.run (q24.run i))⟩) (fun i => Port.infM (q19 (q24.run i)) (q25 i)) q139 q138 :);
        have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ q140 :); have q142 := (Transfer.tr_eq _ _ (inflate (hpSub x y) M) (inflate x (inflate y M)) _ _ q69 q141 :); have q146 := (fun
        (q143 : ShelfModel.Sample) => let q144 := (q12.run (q18.run (q24.run q143)) :); (@q0 (q2 q144) (q5 q144) (q7 q144) (q13 (q18.run (q24.run q143))) (q19 (q24.run q143)) (q25 q143) :) :); (Transfer.doneBase q24.stage _
        (Transfer.finish _ _ q142 q146) :) :); (Transfer.discharge _ _ q27 _ _ q23 q148 :) :); (Transfer.discharge _ _ (HP A B) _ _ q17 q149 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q155 :)
      exact Transfer.doneClose _ _ q157); clear S A B x inflate_subport y M; intro S B A x y M)
  apply Port.infM_subport

lemma rename_inflate {G' : Type} (f : G → G') (M : Op A K G) :
    rename f (inflate x M) = inflate x (rename f M) := by
  (suffices q0 : ∀ {S A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)), Matrix.map (Port.infM x M) (MonoidAlgebra.mapDomain f) = Port.infM x (Matrix.map M (MonoidAlgebra.mapDomain f)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q19 := opObj A K G
      let q44 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q52 := fun (q21 : ShelfModel.Stage) => have q50 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q22 (@Transfer.Prog.models_empty q21) q23 :);
        have q48 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q27 :); have q47 := (fun (q29 : Reidx q21) (q30 : (i : ShelfModel.Sample) → Port (q22 (q29.run i)) (q24 (q29.run i))) (q31 : Rep q29.stage x q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q46 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Matrix (q24 (q29.run (q35.run i))) (q24 (q29.run
        (q35.run i))) (MonoidAlgebra K G)) (q37 : Rep q35.stage M q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q29.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
        (Rep.reidx q23 q29) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q25 q29) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q30 (q35.run i)) q39 (@Rep.reidx _ _ _ x q30 q31 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ q36 q40 q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q29.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q23 q29) q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q42 :); have q45 := (@Transfer.Prog.fits q35.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 q44 M) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q22 (q29.run (q35.run i))⟩, q24 (q29.run (q35.run i))⟩, q30 (q35.run i)⟩, q36 i⟩) q41 q43 :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.discharge _ _ q19 _ _ q34 q46 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q28 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q50 :)
      let q76 := opObj A K G'
      have q90 := fun (q59 : ShelfModel.Stage) => have q88 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 S q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q60 (@Transfer.Prog.models_empty q59) q61 :);
        have q86 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q59 A q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q65 :); have q85 := (fun (q67 : Reidx q59) (q68 : (i : ShelfModel.Sample) → Port (q60 (q67.run i)) (q62 (q67.run i))) (q69 : Rep q67.stage x q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q62 (q67.run i)) q70 (Rep.reidx q63 q67) :);
        have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G')) _ _ q71 :); have q84 := (fun (q73 : Reidx q67.stage) (q74 : (i : ShelfModel.Sample) → Matrix (q62 (q67.run (q73.run i))) (q62 (q67.run
        (q73.run i))) (MonoidAlgebra K G')) (q75 : Rep q73.stage (rename f M) q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q60 (q67.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx
        (Rep.reidx q61 q67) q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q62 (q67.run (q73.run i))) q77 (Rep.reidx (Rep.reidx q63 q67) q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q68 (q73.run i)) q78 (@Rep.reidx _ _ _ x q68 q69 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) q76 _ (rename f M) _ q74 q79 q75 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q60 (q67.run (q73.run i))) q77 (Rep.reidx (Rep.reidx q61 q67) q73) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G')) _ _ q81 :); have q83 := (@Transfer.Prog.fits q73.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G')) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) q76 q44 (rename f M)) (opObj S K G') (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q60 (q67.run (q73.run i))⟩, q62 (q67.run (q73.run i))⟩, q68 (q73.run i)⟩, q74 i⟩) q80 q82 :); (Transfer.doneBase q73.stage _ q83 :) :); (Transfer.discharge _ _ q76 _ _ q72 q84 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q66 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q88 :)
      have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q101 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q100 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q14 :); have q99 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run i))) (q5 (q10.run (q16.run i))) (MonoidAlgebra K G))
        (q18 : Rep q16.stage M q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _
        (fun i => q11 (q16.run i)) q53 (Rep.reidx q12 q16) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ q17 q54 q18 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q52) _ q55 :); have q57 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run i))⟩) (fun i => Port.infM (q11 (q16.run i)) (q17 i)) q20 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rename._proof_1 S K G qi1 G' f (inflate x M)) _ q57 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@rename._proof_1 A K G qi1 G' f M) _ (@Transfer.Prog.models_push _ _ _ q19 _ M _ q17 (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q10) q16)) q18) :); have q92 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G')) q76 q44 (rename f M) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run i))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩) (fun i => Matrix.map (q17 i) (MonoidAlgebra.mapDomain f)) q54 q91 :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q92 :); have q94 := (Transfer.tr_eq _ _ (rename f (inflate x M)) (inflate x (rename f M)) _ _ q58 q93 :); have q97 := (fun (q95 : ShelfModel.Sample) => @q0
        (q2 (q10.run (q16.run q95))) (q5 (q10.run (q16.run q95))) (q11 (q16.run q95)) (q17 q95) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q94 q97) :) :); (Transfer.discharge _ _ q19 _ _ q15 q99 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q9 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
      exact Transfer.doneClose _ _ q105); clear S A x rename_inflate M; intro S A x M)
  symm
  exact x.vary_map (fun _ => M) _ (by simp)

section predicates
variable [hs : Nonempty S]

@[simp] lemma inflate_bdd (M : Op A K G) (c : ℝˢ) :
    (inflate x M).Bdd c ↔ M.Bdd c := by
  (suffices q0 : ∀ {S : Type} [hs : Nonempty S] {A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)) (c : ℝ), (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (Port.infM x M i j).coeff g)‖ ≤ Real.exp c) ↔ ∀ (i j : A) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (M i j).coeff g)‖ ≤ Real.exp c from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q20 := opObj A K G
      have q54 := fun (q24 : ShelfModel.Stage) => have q52 := (fun (q25 : ShelfModel.Sample → Type) (q26 : Rep q24 S q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q25
        (@Transfer.Prog.models_empty q24) q26 :); have q50 := (fun (q27 : ShelfModel.Sample → Type) (q28 : Rep q24 A q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q27 q29 q28 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q30 :); have q49 := (fun (q32 : Reidx q24) (q33 : (i : ShelfModel.Sample) → Port (q25 (q32.run i)) (q27 (q32.run i))) (q34 : Rep q32.stage x q33) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q27 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q28 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ A _ (fun i => q27 (q32.run i)) q35 (Rep.reidx q28 q32) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q36 :); have q48 := (fun
        (q38 : Reidx q32.stage) (q39 : (i : ShelfModel.Sample) → Matrix (q27 (q32.run (q38.run i))) (q27 (q32.run (q38.run i))) (MonoidAlgebra K G)) (q40 : Rep q38.stage M q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q25 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q26 q32) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q27 (q32.run (q38.run i))) q41 (Rep.reidx (Rep.reidx q28 q32) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q33 (q38.run i)) q42
        (@Rep.reidx _ _ _ x q33 q34 q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ q39 q43 q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ S _ (fun i => q25 (q32.run (q38.run i))) q41 (Rep.reidx (Rep.reidx q26 q32) q38) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q45 :);
        have q47 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ =>
        Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) M) (opObj S K G)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q25 (q32.run (q38.run i))⟩, q27 (q32.run (q38.run i))⟩, q33 (q38.run i)⟩, q39 i⟩) q44 q46 :); (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ q20 _ _ q37 q48 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q31 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) Type) q52 :)
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q77 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i))) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q75 := (fun (q6 : ShelfModel.Sample → Type)
        (q7 : Rep q4.stage A q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q6 q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q9 :); have q74 := (fun
        (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Port (q2 (q4.run (q11.run i))) (q6 (q11.run i))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q6 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q7 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run i)) q14 (Rep.reidx q7 q11) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q73 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q6 (q11.run (q17.run i))) (q6 (q11.run
        (q17.run i))) (MonoidAlgebra K G)) (q19 : Rep q17.stage M q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q11.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q17) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run (q17.run i))) q23
        (Rep.reidx (Rep.reidx q7 q11) q17) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q12 (q17.run i)) q55 (Rep.reidx q13 q17) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ q18 q56 q19 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q57 :); have q59 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q17.run i)))⟩)
        (fun i => Port.infM (q12 (q17.run i)) (q18 i)) q23 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q6 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx (Rep.reidx q7 q11) q17) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q20 _ M _ q18 q62 q19 :); have q71 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q17.stage c q21) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ q21 q59 q22 :); have q61 := (@Transfer.Prog.tr_readProp q17.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ =>
        ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) (inflate x M)) c) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q17.run i)))⟩, Port.infM (q12 (q17.run i)) (q18 i)⟩, q21 i⟩) q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ c _ q21 q63 q22 :);
        have q65 := (@Transfer.Prog.tr_readProp q17.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) M) c) (fun i => ⟨⟨⟨PUnit.unit, q6 (q11.run (q17.run i))⟩, q18 i⟩, q21 i⟩) q64 :); have q66 := (Transfer.tr_iff
        (Bdd (inflate x M) c) (Bdd M c) _ _ q61 q65 :); have q69 := (fun (q67 : ShelfModel.Sample) => @q0 _ (q5 (q11.run (q17.run q67))) (q6 (q11.run (q17.run q67))) (q12 (q17.run q67)) (q18 q67) (q21 q67) :); (Transfer.doneBase q17.stage _
        (Transfer.finish _ _ q66 q69) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℝ) q71 :) :); (Transfer.discharge _ _ q20 _ _ q16 q73 :) :); (Transfer.discharge _ _ (HP S A) _ _ q10 q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q75 :) :); (Transfer.dischargeProof _ _ _ hs _ (Transfer.tr_nonempty _ _ q3) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q79 :)
      exact Transfer.doneClose _ _ q81); clear S A x hs inflate_bdd M c; intro S hs A x M c)
  exact x.all_infM_iff (fun m => ∀ g (v : Arch K), ‖v (m.coeff g)‖ ≤ Real.exp c)
    (by simp [Real.exp_nonneg]) M

@[simp] lemma inflate_supported (M : Op A K G) (s : Set G) :
    (inflate x M).Supported s ↔ M.Supported s := by
  (suffices q0 : ∀ {S : Type} [hs : Nonempty S] {A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)), (∀ (i j : S) (g : G), DFunLike.coe (Port.infM x M i j).coeff g ≠ 0 → g ∈ s) ↔ ∀ (i j : A) (g : G), DFunLike.coe
     (M i j).coeff g ≠ 0 → g ∈ s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q21 := opObj A K G
      have q53 := fun (q23 : ShelfModel.Stage) => have q51 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q49 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 A q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q29 :); have q48 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → Port (q24 (q31.run i)) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q35 :); have q47 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run
        (q37.run i))) (MonoidAlgebra K G)) (q39 : Rep q37.stage M q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
        (Rep.reidx q25 q31) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q27 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q32 (q37.run i)) q41 (@Rep.reidx _ _ _ x q32 q33 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q38 q42 q39 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q25 q31) q37) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q44 :); have q46 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) x) M) (opObj S K G)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q31.run (q37.run i))⟩, q26 (q31.run (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q43 q45 :); (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.discharge _ _ q21 _ _ q36 q47 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q30 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q51 :)
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q69 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q67 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage A q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q66 := (fun (q12 : Reidx q5.stage)
        (q13 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q12.run i))) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q65 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q7 (q12.run (q18.run i))) (q7 (q12.run (q18.run i))) (MonoidAlgebra K G))
        (q20 : Rep q18.stage M q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q18) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q54 (Rep.reidx q14 q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q19 q55 q20 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q56 :); have q58 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩) (fun i => Port.infM (q13 (q18.run i)) (q19 i)) q22 q57 :);
        have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (ρ.2 i j).coeff g ≠ 0 → g ∈ s) _ _ q58 :); have q60 := (Transfer.tr_iff (Supported (inflate x M) s) (Supported M s) _ _ q59
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q21 _ M _ q19 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q12) q18)) q20)) :);
        have q63 := (fun (q61 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q18.run q61))) (q7 (q12.run (q18.run q61))) (q13 (q18.run q61)) (q19 q61) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q60 q63) :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q65 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q67 :) :); (Transfer.dischargeProof _ _ _ hs _
        (Transfer.tr_nonempty _ _ q3) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); clear S A x hs inflate_supported M; intro S hs A x M)
  exact x.all_infM_iff (fun m => ∀ g, m.coeff g ≠ 0 → g ∈ s) (by simp) M

@[simp] lemma inflate_integral (M : Op A K G) :
    (inflate x M).Integral ↔ M.Integral := by
  (suffices q0 : ∀ {S : Type} [hs : Nonempty S] {A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)), (∀ (i j : S) (g : G), IsIntegral ℤ (DFunLike.coe (Port.infM x M i j).coeff g)) ↔ ∀ (i j : A) (g : G), IsIntegral ℤ (DFunLike.coe
     (M i j).coeff g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q21 := opObj A K G
      have q53 := fun (q23 : ShelfModel.Stage) => have q51 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q49 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 A q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q29 :); have q48 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → Port (q24 (q31.run i)) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q35 :); have q47 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run
        (q37.run i))) (MonoidAlgebra K G)) (q39 : Rep q37.stage M q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
        (Rep.reidx q25 q31) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q27 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q32 (q37.run i)) q41 (@Rep.reidx _ _ _ x q32 q33 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q38 q42 q39 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q25 q31) q37) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q44 :); have q46 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) x) M) (opObj S K G)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q31.run (q37.run i))⟩, q26 (q31.run (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q43 q45 :); (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.discharge _ _ q21 _ _ q36 q47 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q30 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q51 :)
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q69 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q67 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage A q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q66 := (fun (q12 : Reidx q5.stage)
        (q13 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q12.run i))) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q65 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q7 (q12.run (q18.run i))) (q7 (q12.run (q18.run i))) (MonoidAlgebra K G))
        (q20 : Rep q18.stage M q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q18) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q54 (Rep.reidx q14 q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q19 q55 q20 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q56 :); have q58 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩) (fun i => Port.infM (q13 (q18.run i)) (q19 i)) q22 q57 :);
        have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i j : ρ.1.2) (g : G), IsIntegral ℤ (DFunLike.coe (ρ.2 i j).coeff g)) _ _ q58 :); have q60 := (Transfer.tr_iff (Integral (inflate x M)) (Integral M) _ _ q59
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q21 _ M _ q19 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q12) q18)) q20)) :);
        have q63 := (fun (q61 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q18.run q61))) (q7 (q12.run (q18.run q61))) (q13 (q18.run q61)) (q19 q61) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q60 q63) :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q65 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q67 :) :); (Transfer.dischargeProof _ _ _ hs _
        (Transfer.tr_nonempty _ _ q3) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); clear S A x hs inflate_integral M; intro S hs A x M)
  exact x.all_infM_iff (fun m => ∀ g, IsIntegral ℤ (m.coeff g)) (by simp [isIntegral_zero]) M

@[simp] lemma inflate_integralAt {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (inflate x M).IntegralAt v ↔ M.IntegralAt v := by
  (suffices q0 : ∀ {S : Type} [hs : Nonempty S] {A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)), (∀ (i j : S) (g : G), ‖DFunLike.coe v (DFunLike.coe (Port.infM x M i j).coeff g)‖ ≤ 1) ↔ ∀ (i j : A) (g : G), ‖DFunLike.coe v
     (DFunLike.coe (M i j).coeff g)‖ ≤ 1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q21 := opObj A K G
      let q46 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q54 := fun (q23 : ShelfModel.Stage) => have q52 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q50 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 A q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q29 :); have q49 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → Port (q24 (q31.run i)) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q35 :); have q48 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run
        (q37.run i))) (MonoidAlgebra K G)) (q39 : Rep q37.stage M q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
        (Rep.reidx q25 q31) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q27 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q32 (q37.run i)) q41 (@Rep.reidx _ _ _ x q32 q33 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q38 q42 q39 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q25 q31) q37) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q44 :); have q47 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q46 A) x) M) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q31.run (q37.run i))⟩, q26 (q31.run
        (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q43 q45 :); (Transfer.doneBase q37.stage _ q47 :) :); (Transfer.discharge _ _ q21 _ _ q36 q48 :) :); (Transfer.discharge _ _ (HP S A) _ _ q30 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q52 :)
      have q60 := primeFact p
      have q61 := FinEmb._proof_1 p
      have q62 := FinEmb._proof_2 p
      have q63 := FinEmb._proof_3 p
      have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q74 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q72 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q5.stage A q7) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q10 :); have q71 := (fun (q12 : Reidx q5.stage)
        (q13 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q12.run i))) (q7 (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q8 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run i)) q15 (Rep.reidx q8 q12) :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q70 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Matrix (q7 (q12.run (q18.run i))) (q7 (q12.run (q18.run i))) (MonoidAlgebra K G))
        (q20 : Rep q18.stage M q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q12) q18) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q7 (q12.run (q18.run i))) q22 (Rep.reidx (Rep.reidx q8 q12) q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q13 (q18.run i)) q55 (Rep.reidx q14 q18) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q21 _ M _ q19 q56 q20 :);
        have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q57 :); have q59 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) q46
        (inflate x M) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩) (fun i => Port.infM (q13 (q18.run i)) (q19 i)) q22 q58 :); have q64 := (@Transfer.Prog.tr_readProp q18.stage ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) (fun ρ => ∀ (i j : ρ.1.2) (g : G), ‖DFunLike.coe v (DFunLike.coe (ρ.2 i j).coeff g)‖ ≤ 1) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) q46
        (inflate x M)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩, Port.infM (q13 (q18.run i)) (q19 i)⟩) q59 :); have q65 := (Transfer.tr_iff (IntegralAt v (inflate x M)) (IntegralAt v M) _ _ q64
        (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q21 _ M _ q19 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q8 q12) q18)) q20)) :);
        have q68 := (fun (q66 : ShelfModel.Sample) => @q0 _ (q6 (q12.run (q18.run q66))) (q7 (q12.run (q18.run q66))) (q13 (q18.run q66)) (q19 q66) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q65 q68) :) :);
        (Transfer.discharge _ _ q21 _ _ q17 q70 :) :); (Transfer.discharge _ _ (HP S A) _ _ q11 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage (Type 1) Type) q72 :) :); (Transfer.dischargeProof _ _ _ hs _
        (Transfer.tr_nonempty _ _ q3) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q76 :)
      exact Transfer.doneClose _ _ q78); clear S A x hs inflate_integralAt M; intro S hs A x M)
  exact x.all_infM_iff (fun m => ∀ g, ‖v (m.coeff g)‖ ≤ 1) (by simp) M

@[simp] lemma logHouse_inflate (M : Op A K G) :
    (inflate x M).logHouse = M.logHouse := by
  have h : ∀ c, _ := inflate_bdd x M
  (suffices q0 : ∀ {S A : Type} (x : Port S A) (M : Matrix A A (MonoidAlgebra K G)), (∀ (c : ℝ), (∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (Port.infM x M i j).coeff g)‖ ≤ Real.exp c) ↔ ∀ (i j : A) (g : G)
     (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
     (M i j).coeff g)‖ ≤ Real.exp c) → sInf {c | 0 ≤ c ∧ ∀ (i j : S) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
                                               (Port.infM x M i j).coeff g)‖ ≤ Real.exp c} = sInf {c | 0 ≤ c ∧ ∀ (i j : A) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (M i j).coeff g)‖ ≤ Real.exp c} from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q19 := opObj A K G
      let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      let q49 := opObj S K G
      have q57 := fun (q25 : ShelfModel.Stage) => have q55 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q25 S q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q26 (@Transfer.Prog.models_empty q25) q27 :);
        have q53 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q25 A q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q28 q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q31 :); have q52 := (fun (q33 : Reidx q25) (q34 : (i : ShelfModel.Sample) → Port (q26 (q33.run i)) (q28 (q33.run i))) (q35 : Rep q33.stage x q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q28 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q29 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q28 (q33.run i)) q36 (Rep.reidx q29 q33) :);
        have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q37 :); have q51 := (fun (q39 : Reidx q33.stage) (q40 : (i : ShelfModel.Sample) → Matrix (q28 (q33.run (q39.run i))) (q28 (q33.run
        (q39.run i))) (MonoidAlgebra K G)) (q41 : Rep q39.stage M q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q26 (q33.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx
        (Rep.reidx q27 q33) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q28 (q33.run (q39.run i))) q42 (Rep.reidx (Rep.reidx q29 q33) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q34 (q39.run i)) q43 (@Rep.reidx _ _ _ x q34 q35 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ q40 q44 q41 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q26 (q33.run (q39.run i))) q42 (Rep.reidx (Rep.reidx q27 q33) q39) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q46 :); have q50 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q48 A) x) M) q49 (fun i => ⟨⟨⟨⟨PUnit.unit, q26 (q33.run (q39.run i))⟩, q28 (q33.run
        (q39.run i))⟩, q34 (q39.run i)⟩, q40 i⟩) q45 q47 :); (Transfer.doneBase q39.stage _ q50 :) :); (Transfer.discharge _ _ q19 _ _ q38 q51 :) :); (Transfer.discharge _ _ (HP S A) _ _ q32 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q25 (Type 1) Type) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 1) Type) q55 :)
      let q62 := inflate x M
      have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q90 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q89 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q14 :); have q88 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run i))) (q5 (q10.run (q16.run i))) (MonoidAlgebra K G))
        (q18 : Rep q16.stage M q17) => have q71 := (fun (q20 : Obj.El (fixed ℝ)) (q21 : Reidx q16.stage) (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q21.stage q20 q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q10.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q21) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run
        (q16.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q21) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q16.run (q21.run i))) q58 (Rep.reidx
        (@Rep.reidx _ _ _ x q11 q12 q16) q21) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ (fun i => q17 (q21.run i)) q59 (@Rep.reidx _ q19 _ M q17 q18 q21) :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q60 :); have q63 := (@Transfer.Prog.models_push q21.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q49 q48 q62 (fun i =>
        ⟨PUnit.unit, q2 (q10.run (q16.run (q21.run i)))⟩) (fun i => Port.infM (q11 (q16.run (q21.run i))) (q17 (q21.run i))) q24 q61 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ q22 q63 q23 :);
        have q65 := (@Transfer.Prog.tr_readProp q21.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q49 q48 q62) q20) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run (q21.run i)))⟩, Port.infM (q11 (q16.run (q21.run i))) (q17 (q21.run i))⟩, q22 i⟩) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q21) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q19 _ M _ (fun i => q17 (q21.run i)) q66 (@Rep.reidx _ q19 _ M q17 q18 q21) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q20 _ q22 q67 q23 :);
        have q69 := (@Transfer.Prog.tr_readProp q21.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) × ℝ) (fun ρ => ∀ (i j : ρ.1.1.2) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe
        (ρ.1.2 i j).coeff g)‖ ≤ Real.exp ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) q19 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty A) M) q20) (fun i => ⟨⟨⟨PUnit.unit, q5 (q10.run (q16.run (q21.run i)))⟩, q17 (q21.run i)⟩, q22 i⟩) q68 :); (Transfer.tr_iff (Bdd q62 q20)
        (Bdd M q20) _ _ q65 q69 :) :); have q72 := (Transfer.tr_all _ _ (fun c => Bdd q62 c ↔ Bdd M c) (fun i c => (∀ (i_1 j : q2 (q10.run (q16.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (Port.infM (q11 (q16.run i))
        (q17 i) i_1 j).coeff g)‖ ≤ Real.exp c) ↔ ∀ (i_1 j : q5 (q10.run (q16.run i))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q17 i i_1 j).coeff g)‖ ≤ Real.exp c) (@Transfer.tr_std q16.stage Type ℝ) q71 :); have q87 := (fun
        (q73 : Reidx q16.stage) (q74 : ∀ (i : ShelfModel.Sample) (c : ℝ), (∀ (i_1 j : q2 (q10.run (q16.run (q73.run i)))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (Port.infM (q11 (q16.run (q73.run i))) (q17
        (q73.run i)) i_1 j).coeff g)‖ ≤ Real.exp c) ↔ ∀ (i_1 j : q5 (q10.run (q16.run (q73.run i)))) (g : G) (v : Arch K), ‖DFunLike.coe v (DFunLike.coe (q17 (q73.run i) i_1 j).coeff g)‖ ≤ Real.exp c) =>
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run (q73.run i)))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q16) q73) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run (q73.run i)))) q75 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q16.run (q73.run i))) q76 (Rep.reidx (@Rep.reidx _ _ _ x q11 q12 q16) q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _
        (fun i => q17 (q73.run i)) q77 (Rep.reidx q18 q73) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q78 :); have q80 := (@Transfer.Prog.models_push q73.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) q49 q48 q62 (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run (q73.run i)))⟩) (fun i => Port.infM (q11 (q16.run (q73.run i))) (q17 (q73.run i))) q75 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _
        (@logHouse._proof_1 S K G qi1 q62) _ q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@logHouse._proof_1 A K G qi1 M) _ (@Transfer.Prog.models_push _ _ _ q19 _ M _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _
        (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q16) q73)) (Rep.reidx q18 q73)) :); have q83 := (Transfer.tr_eq _ _ (logHouse q62) (logHouse M) _ _ q81 q82 :); have q85 := (fun
        (q84 : ShelfModel.Sample) => q0 _ _ (q74 q84) :); (Transfer.doneBase q73.stage _ (Transfer.finish _ _ q83 q85) :) :); (Transfer.dischargeProof _ _ _ h _ q72 q87 :) :); (Transfer.discharge _ _ q19 _ _ q15 q88 :) :);
        (Transfer.discharge _ _ (HP S A) _ _ q9 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :)
      exact Transfer.doneClose _ _ q94); clear S A x hs logHouse_inflate M h; intro S A x M h)
  simp_rw [h]

@[simp] lemma cost_inflate (M : Op A K G) :
    (inflate x M).cost n = M.cost n := by simp [cost]

@[simp] lemma inflate_finiteSupport (M : Op A K G) :
    (inflate x M).FiniteSupport ↔ M.FiniteSupport := by simp [FiniteSupport]

@[simp] lemma inflate_good (M : Op A K G) :
    (inflate x M).Good n ↔ M.Good n := by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;> simp_all

@[simp] lemma inflate_local {p : Nat.Primes} (v : FinEmb K p) (M : Op A K G) :
    (inflate x M).Local v ↔ M.Local v := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> simp_all

@[simp] lemma inflate_pure [Group G] (M : Op A K G) :
    (inflate x M).Pure ↔ M.Pure := inflate_supported ..

end predicates

variable [Group G]

lemma matrix_inflate (M : Op A K G) :
    (inflate x M).matrix = hpInflate x M.matrix := by
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : Type}, ∀ (x11 : Port x9 x10), ∀ (x12 : Matrix x10 x10 (MonoidAlgebra K G)), @Eq (Matrix x9 x9 K) (@Matrix.map x9 x9 (MonoidAlgebra K G) K (@Port.infM x9 x10
     (MonoidAlgebra K G) x11 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x12) (fun a => DFunLike.coe a.coeff 1)) (Port.infM x11 (Matrix.map x12 fun a => DFunLike.coe a.coeff 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := GermKit.U.standard Type
      let q19 := opObj A K G
      let q44 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q52 := fun (q21 : ShelfModel.Stage) => have q50 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q22 (@Transfer.Prog.models_empty q21) q23 :);
        have q48 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q27 :); have q47 := (fun (q29 : Reidx q21) (q30 : (i : ShelfModel.Sample) → Port (q22 (q29.run i)) (q24 (q29.run i))) (q31 : Rep q29.stage x q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q46 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Matrix (q24 (q29.run (q35.run i))) (q24 (q29.run
        (q35.run i))) (MonoidAlgebra K G)) (q37 : Rep q35.stage M q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q29.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
        (Rep.reidx q23 q29) q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q25 q29) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q30 (q35.run i)) q39 (@Rep.reidx _ _ _ x q30 q31 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ q36 q40 q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q29.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q23 q29) q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q42 :); have q45 := (@Transfer.Prog.fits q35.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 q44 M) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q22 (q29.run (q35.run i))⟩, q24 (q29.run (q35.run i))⟩, q30 (q35.run i)⟩, q36 i⟩) q41 q43 :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.discharge _ _ q19 _ _ q34 q46 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q28 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q50 :)
      have q90 := fun (q59 : ShelfModel.Stage) => have q88 := (fun (q60 : ShelfModel.Sample → Type) (q61 : Rep q59 S q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q60 (@Transfer.Prog.models_empty q59) q61 :);
        have q86 := (fun (q62 : ShelfModel.Sample → Type) (q63 : Rep q59 A q62) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q65 :); have q85 := (fun (q67 : Reidx q59) (q68 : (i : ShelfModel.Sample) → Port (q60 (q67.run i)) (q62 (q67.run i))) (q69 : Rep q67.stage x q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q62 (q67.run i)) (@Transfer.Prog.models_empty q67.stage) (Rep.reidx q63 q67) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q62 (q67.run i)) q70 (Rep.reidx q63 q67) :);
        have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q71 :); have q83 := (fun (q73 : Reidx q67.stage) (q74 : (i : ShelfModel.Sample) → Matrix (q62 (q67.run (q73.run i))) (q62 (q67.run (q73.run i))) K)
        (q75 : Rep q73.stage (matrix M) q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q60 (q67.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q61 q67) q73) :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q62 (q67.run (q73.run i))) q76 (Rep.reidx (Rep.reidx q63 q67) q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _
        (fun i => q68 (q73.run i)) q77 (@Rep.reidx _ _ _ x q68 q69 q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) _ (matrix M) _ q74 q78 q75 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ S _ (fun i => q60 (q67.run (q73.run i))) q76 (Rep.reidx (Rep.reidx q61 q67) q73) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q80 :); have q82 := (@Transfer.Prog.fits q73.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 K) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) q44 (matrix M)) (HMatrix S S K) (fun i => ⟨⟨⟨⟨PUnit.unit, q60 (q67.run (q73.run i))⟩, q62 (q67.run (q73.run i))⟩, q68
        (q73.run i)⟩, q74 i⟩) q79 q81 :); (Transfer.doneBase q73.stage _ q82 :) :); (Transfer.discharge _ _ (HMatrix A A K) _ _ q72 q83 :) :); (Transfer.discharge _ _ (HP S A) _ _ q66 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q59 (Type 1) Type) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 1) Type) q88 :)
      have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q101 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q100 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q14 :); have q99 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run i))) (q5 (q10.run (q16.run i))) (MonoidAlgebra K G))
        (q18 : Rep q16.stage M q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) q20 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _
        (fun i => q11 (q16.run i)) q53 (Rep.reidx q12 q16) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q19 _ M _ q17 q54 q18 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q52) _ q55 :); have q57 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) (inflate x M) (fun i => ⟨PUnit.unit, q2 (q10.run (q16.run i))⟩) (fun i => Port.infM (q11 (q16.run i)) (q17 i)) q20 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2
        (inflate x M)) _ q57 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 A K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ q19 _ M _ q17 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q10) q16)) q18) :); have q92 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K)
        (HMatrix A A K) q44 (matrix M) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run i))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩) (fun i => Matrix.map (q17 i) fun a => DFunLike.coe a.coeff 1) q54 q91 :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q92 :); have q94 := (Transfer.tr_eq _ _ (matrix (inflate x M)) (hpInflate x (matrix M)) _ _ q58 q93 :); have q97 := (fun (q95 : ShelfModel.Sample) => @q0
        (q2 (q10.run (q16.run q95))) (q5 (q10.run (q16.run q95))) (q11 (q16.run q95)) (q17 q95) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q94 q97) :) :); (Transfer.discharge _ _ q19 _ _ q15 q99 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q9 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
      exact Transfer.doneClose _ _ q105); clear S A x matrix_inflate M; intro S A x M)
  symm
  exact x.vary_map (fun _ => M) _ (by simp)


lemma inflate_ofMatrix (M : HMatrix A A K) :
    inflate x (ofMatrix M) = (ofMatrix (hpInflate x M) : Op S K G) := by
  (suffices q0 : ∀ {x9 : Type}, ∀ {x10 : Type}, ∀ (x11 : Port x9 x10), ∀ (x12 : Matrix x10 x10 K), @Eq (Matrix x9 x9 (MonoidAlgebra K G)) (@Port.infM x9 x10 (MonoidAlgebra K G) x11 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero
     (Matrix.map x12 (MonoidAlgebra.single 1))) (Matrix.map (Port.infM x11 x12) (MonoidAlgebra.single 1)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      let q4 := GermKit.U.standard Type
      let q36 := opObj A K G
      let q43 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q51 := fun (q19 : ShelfModel.Stage) => have q49 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 S q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q20 (@Transfer.Prog.models_empty q19) q21 :);
        have q47 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q19 A q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q22 q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q25 :); have q46 := (fun (q27 : Reidx q19) (q28 : (i : ShelfModel.Sample) → Port (q20 (q27.run i)) (q22 (q27.run i))) (q29 : Rep q27.stage x q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q22 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q23 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q22 (q27.run i)) q30 (Rep.reidx q23 q27) :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q31 :); have q45 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Matrix (q22 (q27.run (q33.run i))) (q22 (q27.run
        (q33.run i))) (MonoidAlgebra K G)) (q35 : Rep q33.stage (I := q36) (α := fun (i : ShelfModel.Sample) => Matrix (q22 (q27.run (q33.run i))) (q22 (q27.run (q33.run i))) (MonoidAlgebra K G)) (ofMatrix M) q34) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q20 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q21 q27) q33) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q22 (q27.run (q33.run i))) q37 (Rep.reidx (Rep.reidx q23 q27) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q28 (q33.run i)) q38
        (@Rep.reidx _ _ _ x q28 q29 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q36 _ (ofMatrix M) _ q34 q39 q35 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q20 (q27.run (q33.run i))) q37 (Rep.reidx (Rep.reidx q21 q27) q33) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q41 :); have q44 := (@Transfer.Prog.fits q33.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q36 q43 (ofMatrix M)) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q27.run (q33.run i))⟩, q22 (q27.run (q33.run i))⟩, q28
        (q33.run i)⟩, q34 i⟩) q40 q42 :); (Transfer.doneBase q33.stage _ q44 :) :); (Transfer.discharge _ _ q36 _ _ q32 q45 :) :); (Transfer.discharge _ _ (HP S A) _ _ q26 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19
        (Type 1) Type) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q49 :)
      have q89 := fun (q58 : ShelfModel.Stage) => have q87 := (fun (q59 : ShelfModel.Sample → Type) (q60 : Rep q58 S q59) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q59 (@Transfer.Prog.models_empty q58) q60 :);
        have q85 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q58 A q61) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q61 q63 q62 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q64 :); have q84 := (fun (q66 : Reidx q58) (q67 : (i : ShelfModel.Sample) → Port (q59 (q66.run i)) (q61 (q66.run i))) (q68 : Rep q66.stage x q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q61 (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q62 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q61 (q66.run i)) q69 (Rep.reidx q62 q66) :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q70 :); have q82 := (fun (q72 : Reidx q66.stage) (q73 : (i : ShelfModel.Sample) → Matrix (q61 (q66.run (q72.run i))) (q61 (q66.run (q72.run i))) K)
        (q74 : Rep q72.stage M q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q59 (q66.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q60 q66) q72) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q61 (q66.run (q72.run i))) q75 (Rep.reidx (Rep.reidx q62 q66) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _
        (fun i => q67 (q72.run i)) q76 (@Rep.reidx _ _ _ x q67 q68 q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) _ M _ q73 q77 q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ S _ (fun i => q59 (q66.run (q72.run i))) q75 (Rep.reidx (Rep.reidx q60 q66) q72) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q79 :); have q81 := (@Transfer.Prog.fits q72.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 K) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) q43 M) (HMatrix S S K) (fun i => ⟨⟨⟨⟨PUnit.unit, q59 (q66.run (q72.run i))⟩, q61 (q66.run (q72.run i))⟩, q67
        (q72.run i)⟩, q73 i⟩) q78 q80 :); (Transfer.doneBase q72.stage _ q81 :) :); (Transfer.discharge _ _ (HMatrix A A K) _ _ q71 q82 :) :); (Transfer.discharge _ _ (HP S A) _ _ q65 q84 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q58 (Type 1) Type) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 1) Type) q87 :)
      have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q101 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q100 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q14 :); have q98 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q16.run i))) (q5 (q10.run (q16.run i))) K) (q18 : Rep q16.stage M q17) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q5 (q10.run (q16.run i))) q52 (Rep.reidx (Rep.reidx q6 q10) q16) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q16.run i)) q53
        (@Rep.reidx _ _ _ x q11 q12 q16) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 A K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ q17 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _
        (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q10) q16)) q18) :); have q56 := (@Transfer.Prog.models_push q16.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) q36 q43 (ofMatrix M) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q16.run i))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩) (fun i => Matrix.map (q17 i) (MonoidAlgebra.single 1)) q54 q55 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q56 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ (@Transfer.Prog.models_push _ _ _ _ q43 M _ q17 q54 q18) :);
        have q91 := (@Transfer.Prog.models_push q16.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 K) (HMatrix S S K) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) (hpInflate x M) (fun i => ⟨PUnit.unit, q2
        (q10.run (q16.run i))⟩) (fun i => Port.infM (q11 (q16.run i)) (q17 i)) q52 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ofMatrix._proof_1 S K G qi1 qi2 (hpInflate x M)) _ q91 :); have q93 := (Transfer.tr_eq _ _ (inflate x
        (ofMatrix M)) (ofMatrix (hpInflate x M)) _ _ q57 q92 :); have q96 := (fun (q94 : ShelfModel.Sample) => @q0 (q2 (q10.run (q16.run q94))) (q5 (q10.run (q16.run q94))) (q11 (q16.run q94)) (q17 q94) :); (Transfer.doneBase q16.stage _
        (Transfer.finish _ _ q93 q96) :) :); (Transfer.discharge _ _ (HMatrix A A K) _ _ q15 q98 :) :); (Transfer.discharge _ _ (HP S A) _ _ q9 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q101 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
      exact Transfer.doneClose _ _ q105); clear S A x inflate_ofMatrix M; intro S A x M)
  exact x.vary_map (fun _ => M) _ (by simp)

variable [HIdx S] [HIdx A]

@[simp] lemma inflate_mul (M N : Op A K G) :
    inflate x (M * N) = inflate x M * inflate x N := by
  (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : Type}, ∀ (x14 : Port x12 x13), ∀ (capture : Fintype x13), ∀ (x16 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x17 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x18 : Fintype x12), @Eq (Matrix x12 x12
     (MonoidAlgebra K G)) (@Port.infM x12 x13 (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@HMul.hMul (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13
     (MonoidAlgebra K G)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x13 x13 x13 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _)))
     (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) x16 x17)) (@HMul.hMul (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G))
     (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid x12 x12 x12 (MonoidAlgebra K G) _ (@Distrib.toMul (MonoidAlgebra K G) (@instDistribOfSemiring (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Semiring.toAddCommMonoid
     (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))) (@Port.infM x12 x13 (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x16) (@Port.infM x12 x13
     (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x17)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q13 := HP S A
      let q23 := opObj A K G
      let q59 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q67 := fun (q36 : ShelfModel.Stage) => have q65 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 S q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q37 (@Transfer.Prog.models_empty q36) q38 :);
        have q63 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q36 A q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q39 q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q42 :); have q62 := (fun (q44 : Reidx q36) (q45 : (i : ShelfModel.Sample) → Port (q37 (q44.run i)) (q39 (q44.run i))) (q46 : Rep q44.stage x q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q39 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q40 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q39 (q44.run i)) q47 (Rep.reidx q40 q44) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q48 :); have q61 := (fun (q50 : Reidx q44.stage) (q51 : (i : ShelfModel.Sample) → Matrix (q39 (q44.run (q50.run i))) (q39 (q44.run
        (q50.run i))) (MonoidAlgebra K G)) (q52 : Rep q50.stage (M * N) q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q37 (q44.run (q50.run i))) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx
        (Rep.reidx q38 q44) q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q39 (q44.run (q50.run i))) q53 (Rep.reidx (Rep.reidx q40 q44) q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q45 (q50.run i)) q54 (@Rep.reidx _ q13 _ x q45 q46 q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 _ (M * N) _ q51 q55 q52 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q37 (q44.run (q50.run i))) q53 (Rep.reidx (Rep.reidx q38 q44) q50) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q57 :); have q60 := (@Transfer.Prog.fits q50.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 q59 (M * N)) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q37 (q44.run (q50.run i))⟩, q39 (q44.run (q50.run i))⟩, q45 (q50.run i)⟩, q51 i⟩) q56 q58 :); (Transfer.doneBase q50.stage _ q60 :) :); (Transfer.discharge _ _ q23 _ _ q49 q61 :) :);
        (Transfer.discharge _ _ q13 _ _ q43 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q65 :)
      have q73 := @HMatrix.mul._proof_1 A A A (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi4 M N
      have q83 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (inflate x M) (inflate x N)
      have q117 := fun (q87 : ShelfModel.Stage) => have q115 := (fun (q88 : ShelfModel.Sample → Type) (q89 : Rep q87 S q88) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q88 (@Transfer.Prog.models_empty q87) q89 :);
        have q113 := (fun (q90 : ShelfModel.Sample → Type) (q91 : Rep q87 A q90) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q90 q92 q91 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q93 :); have q112 := (fun (q95 : Reidx q87) (q96 : (i : ShelfModel.Sample) → Port (q88 (q95.run i)) (q90 (q95.run i))) (q97 : Rep q95.stage x q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q90 (q95.run i)) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q91 q95) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q90 (q95.run i)) q98 (Rep.reidx q91 q95) :);
        have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q99 :); have q111 := (fun (q101 : Reidx q95.stage) (q102 : (i : ShelfModel.Sample) → Matrix (q90 (q95.run (q101.run i))) (q90 (q95.run
        (q101.run i))) (MonoidAlgebra K G)) (q103 : Rep q101.stage M q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q88 (q95.run (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx
        (Rep.reidx q89 q95) q101) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q90 (q95.run (q101.run i))) q104 (Rep.reidx (Rep.reidx q91 q95) q101) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q96 (q101.run i)) q105 (@Rep.reidx _ q13 _ x q96 q97 q101) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 _ M _ q102 q106 q103 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q88 (q95.run (q101.run i))) q104 (Rep.reidx (Rep.reidx q89 q95) q101) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q108 :); have q110 := (@Transfer.Prog.fits q101.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 q59 M) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q88 (q95.run (q101.run i))⟩, q90 (q95.run (q101.run i))⟩, q96 (q101.run i)⟩, q102 i⟩) q107 q109 :); (Transfer.doneBase q101.stage _ q110 :) :); (Transfer.discharge _ _ q23 _ _ q100 q111 :) :);
        (Transfer.discharge _ _ q13 _ _ q94 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 1) Type) q115 :)
      let q119 := HMatrix S S (MonoidAlgebra K G)
      let q120 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S) S) idxFin
      have q152 := fun (q122 : ShelfModel.Stage) => have q150 := (fun (q123 : ShelfModel.Sample → Type) (q124 : Rep q122 S q123) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q123
        (@Transfer.Prog.models_empty q122) q124 :); have q148 := (fun (q125 : ShelfModel.Sample → Type) (q126 : Rep q122 A q125) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q125 q127 q126 :);
        have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q128 :); have q147 := (fun (q130 : Reidx q122) (q131 : (i : ShelfModel.Sample) → Port (q123 (q130.run i)) (q125 (q130.run i)))
        (q132 : Rep q130.stage x q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q125 (q130.run i)) (@Transfer.Prog.models_empty q130.stage) (Rep.reidx q126 q130) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q125 (q130.run i)) q133 (Rep.reidx q126 q130) :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q134 :);
        have q146 := (fun (q136 : Reidx q130.stage) (q137 : (i : ShelfModel.Sample) → Matrix (q125 (q130.run (q136.run i))) (q125 (q130.run (q136.run i))) (MonoidAlgebra K G)) (q138 : Rep q136.stage N q137) =>
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q123 (q130.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q124 q130) q136) :); have q140 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q125 (q130.run (q136.run i))) q139 (Rep.reidx (Rep.reidx q126 q130) q136) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q131 (q136.run i)) q140
        (@Rep.reidx _ q13 _ x q131 q132 q136) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 _ N _ q137 q141 q138 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q123 (q130.run (q136.run i))) q139 (Rep.reidx (Rep.reidx q124 q130) q136) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q143 :);
        have q145 := (@Transfer.Prog.fits q136.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ =>
        Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 q59 N) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q123 (q130.run
        (q136.run i))⟩, q125 (q130.run (q136.run i))⟩, q131 (q136.run i)⟩, q137 i⟩) q142 q144 :); (Transfer.doneBase q136.stage _ q145 :) :); (Transfer.discharge _ _ q23 _ _ q135 q146 :) :); (Transfer.discharge _ _ q13 _ _ q129 q147 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 (Type 1) Type) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 (Type 1) Type) q150 :)
      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q168 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q167 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q165 := (fun (q14 : Reidx q10.stage) (q15 : (i : ShelfModel.Sample) → Fintype (q5
        (q10.run (q14.run i)))) (q16 : Rep q14.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q5 (q10.run (q14.run i)))) idxFin q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5
        (q10.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q6 q10) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q14.run i))) q17 (Rep.reidx
        (Rep.reidx q6 q10) q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q18 :); have q164 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run
        (q14.run (q20.run i)))) (q5 (q10.run (q14.run (q20.run i)))) (MonoidAlgebra K G)) (q22 : Rep q20.stage M q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q14.run (q20.run i))))
        (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q14) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q14.run (q20.run i)))) q24 (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q14) q20) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q25 :); have q163 := (fun (q27 : Reidx q20.stage) (q28 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run
        (q14.run (q20.run (q27.run i))))) (q5 (q10.run (q14.run (q20.run (q27.run i))))) (MonoidAlgebra K G)) (q29 : Rep q27.stage N q28) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q14) q20) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q14.run (q20.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fintype ρ.2) _ _ q31 :); have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q14) q20) q27 :); have q162 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Fintype (q2 (q10.run (q14.run (q20.run (q27.run
        (q33.run i))))))) (q35 : Rep q33.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q10.run (q14.run (q20.run (q27.run (q33.run i))))))) idxFin q34) => have q68 := (Rep.reidx (@Rep.reidx _ q13 _ x _
        (@Rep.reidx _ q13 _ x _ (@Rep.reidx _ q13 _ x q11 q12 q14) q20) q27) q33 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q14.run (q20.run (q27.run (q33.run i))))))
        (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ S _ q30 q33) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))) q69
        (Rep.reidx q70 q33) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q11 (q14.run (q20.run (q27.run (q33.run i))))) q71 q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q5 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q70 q33) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run
        (q14.run (q20.run (q27.run (q33.run i)))))) q74 (Rep.reidx q70 q33) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))) q75 (Rep.reidx q70 q33) :);
        have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q20) q27) q33 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q15 (q20.run (q27.run
        (q33.run i)))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix A A (MonoidAlgebra K G)) _ M _ (fun i => q21 (q27.run (q33.run i))) q78 (@Rep.reidx _ q23 _ M _
        (@Rep.reidx _ q23 _ M q21 q22 q27) q33) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (HMatrix A A (MonoidAlgebra K G)) _ N _ (fun i => q28 (q33.run i)) q79
        (@Rep.reidx _ q23 _ N q28 q29 q33) :); have q81 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q23 q59 (M * N) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q5 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q11 (q14.run (q20.run (q27.run (q33.run i))))⟩) (fun i => q21 (q27.run (q33.run i)) * q28
        (q33.run i)) q72 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q80) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q67) _ q81 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2
        (q10.run (q14.run (q20.run (q27.run (q33.run i)))))) q69 (@Rep.reidx _ q4 _ S _ q30 q33) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))) q84
        (Rep.reidx q30 q33) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj S) _ idxFin _ q34 q85 q35 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _
        (@Transfer.Prog.models_push _ _ _ q23 q59 M _ _ q72 (@Rep.reidx _ q23 _ M _ (@Rep.reidx _ q23 _ M q21 q22 q27) q33)) :); have q121 := (@Transfer.Prog.models_push q33.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q119 q120 (inflate x M) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q14.run (q20.run (q27.run
        (q33.run i)))))⟩, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q34 i⟩) (fun i => Port.infM (q11 (q14.run (q20.run (q27.run (q33.run i))))) (q21 (q27.run
        (q33.run i)))) q86 q118 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q152) _ (@Transfer.Prog.models_push _ _ _ q23 q59 N _ _ q72 (@Rep.reidx _ q23 _ N q28 q29 q33)) :);
        have q154 := (@Transfer.Prog.models_push q33.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra K G)) q119 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q119 q120 (inflate x M)) (inflate x N) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q2 (q10.run (q14.run (q20.run (q27.run (q33.run i)))))⟩, q34 i⟩, Port.infM (q11 (q14.run (q20.run
        (q27.run (q33.run i))))) (q21 (q27.run (q33.run i)))⟩) (fun i => Port.infM (q11 (q14.run (q20.run (q27.run (q33.run i))))) (q28 (q33.run i))) q121 q153 :); have q155 := (Transfer.tr_eq _ _ (inflate x (M * N))
        (inflate x M * inflate x N) _ _ q82 (Transfer.Prog.rep_read _ _ _ _ _ q83 _ q154) :); have q160 := (fun (q156 : ShelfModel.Sample) => let q157 := (q20.run (q27.run (q33.run q156)) :); let q158 := (q10.run (q14.run q157) :); (@q0
        (q2 q158) (q5 q158) (q11 (q14.run q157)) (q15 q157) (q21 (q27.run (q33.run q156))) (q28 (q33.run q156)) (q34 q156) :) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q155 q160) :) :); (Transfer.discharge _ _
        (FintObj S) _ _ q32 q162 :) :); (Transfer.discharge _ _ q23 _ _ q26 q163 :) :); (Transfer.discharge _ _ q23 _ _ q19 q164 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q165 :) :); (Transfer.discharge _ _ q13 _ _ q9 q167 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q170 :)
      exact Transfer.doneClose _ _ q172); rename_i qc1 qc0; clear S A x qc1 qc0 inflate_mul M N; intro S A x capture M N capture)
  exact x.infM_mul ..

@[simp] lemma inflate_one : inflate x (1 : Op A K G) = 1 := by
  (suffices q0 : ∀ {x10 : Type}, ∀ {x11 : Type}, ∀ (x12 : Port x10 x11), ∀ (capture : DecidableEq x11), ∀ (x14 : DecidableEq x10), @Eq (Matrix x10 x10 (MonoidAlgebra K G)) (@Port.infM x10 x11
     (MonoidAlgebra K G) x12 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@OfNat.ofNat (Matrix x11 x11 (MonoidAlgebra K G)) (nat_lit 1) (@One.toOfNat1 (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.one x11
     (MonoidAlgebra K G) _ (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)) (@AddMonoidWithOne.toOne (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne
     (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring)))))))) (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K G)) (nat_lit 1)
     (@One.toOfNat1 (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.one x10 (MonoidAlgebra K G) _ (@MulZeroClass.toZero (MonoidAlgebra K G) (@instMulZeroClassOfSemiring (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))
     (@AddMonoidWithOne.toOne (MonoidAlgebra K G) (@AddCommMonoidWithOne.toAddMonoidWithOne (MonoidAlgebra K G) (@NonAssocSemiring.toAddCommMonoidWithOne (MonoidAlgebra K G) (@Semiring.toNonAssocSemiring
     (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring))))))) from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q50 := fun (q20 : ShelfModel.Stage) => have q48 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 S q21) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q46 := (fun (q23 : ShelfModel.Sample → Type) (q24 : Rep q20 A q23) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q23 q25 q24 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q26 :); have q45 := (fun (q28 : Reidx q20) (q29 : (i : ShelfModel.Sample) → Port (q21 (q28.run i)) (q23 (q28.run i))) (q30 : Rep q28.stage x q29) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q23 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q24 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ A _ (fun i => q23 (q28.run i)) q31 (Rep.reidx q24 q28) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q32 :); have q44 := (fun
        (q34 : Reidx q28.stage) (q35 : (i : ShelfModel.Sample) → Matrix (q23 (q28.run (q34.run i))) (q23 (q28.run (q34.run i))) (MonoidAlgebra K G)) (q36 : @Rep q34.stage (opObj A K G) (fun i => Matrix (q23 (q28.run (q34.run i))) (q23
        (q28.run (q34.run i))) (MonoidAlgebra K G)) 1 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q21 (q28.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx
        (Rep.reidx q22 q28) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q23 (q28.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q24 q28) q34) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q29 (q34.run i)) q38 (@Rep.reidx _ _ _ x q29 q30 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (opObj A K G) _ 1 _ q35 q39 q36 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q21 (q28.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q22 q28) q34) :);
        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q41 :); have q43 := (@Transfer.Prog.fits q34.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) 1) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q21 (q28.run (q34.run i))⟩, q23 (q28.run (q34.run i))⟩, q29
        (q34.run i)⟩, q35 i⟩) q40 q42 :); (Transfer.doneBase q34.stage _ q43 :) :); (Transfer.discharge _ _ (opObj A K G) _ _ q33 q44 :) :); (Transfer.discharge _ _ (HP S A) _ _ q27 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20 (Type 1) Type) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q48 :)
      have q54 := @HMatrix.instOneElOfZero._proof_1 A (MonoidAlgebra K G) qi4 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q58 := @HMatrix.instOneElOfZero._proof_1 S (MonoidAlgebra K G) qi3 instMulZeroClassOfSemiring.toZero MonoidAlgebra.ring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q69 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q68 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q66 := (fun
        (q12 : Reidx q9.stage) (q13 : (i : ShelfModel.Sample) → DecidableEq (q4 (q9.run (q12.run i)))) (q14 : Rep q12.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q4 (q9.run (q12.run i)))) idxDec q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q9) q12) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q15 :); have q65 := (fun (q17 : Reidx q12.stage) (q18 : (i : ShelfModel.Sample) → DecidableEq (q2 (q9.run (q12.run (q17.run i))))) (q19 : Rep q17.stage
        (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q9.run (q12.run (q17.run i))))) idxDec q18) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run
        (q12.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q12) q17) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run
        (q12.run (q17.run i)))) q51 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q17) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q10 (q12.run (q17.run i))) q52 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q10 q11 q12) q17) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ q54 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q12) q17)) (@Rep.reidx _ _ _ _ q13 q14 q17)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj A K G) _ 1 _ (fun i => 1) q53 q55 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q18 q51 q19 :); have q60 := (Transfer.tr_eq _ _
        (inflate x 1) _ _ _ q57 (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q59) :); have q63 := (fun (q61 : ShelfModel.Sample) => @q0 (q2 (q9.run (q12.run (q17.run q61)))) (q4 (q9.run (q12.run (q17.run q61)))) (q10 (q12.run (q17.run q61)))
        (q13 (q17.run q61)) (q18 q61) :); (Transfer.doneBase q17.stage _ (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q16 q65 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q4 q5 q9))) q66 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q68 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :)
      exact Transfer.doneClose _ _ q73); rename_i qi3 qi4; clear S A x qi3 qi4 inflate_one; intro S A x capture capture)
  exact x.vary_one

@[simp] lemma inflate_zero : inflate x (0 : Op A K G) = 0 := by
  (suffices q0 : ∀ {x10 : Type}, ∀ {x11 : Type}, ∀ (x12 : Port x10 x11), @Eq (Matrix x10 x10 (MonoidAlgebra K G)) (@Port.infM x10 x11 (MonoidAlgebra K G) x12 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@OfNat.ofNat
     (Matrix x11 x11 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x11 x11 (MonoidAlgebra K G)) (@Matrix.zero x11 x11 (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G)
     (@AddMonoid.toAddZeroClass (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid))))))) (@OfNat.ofNat (Matrix x10 x10 (MonoidAlgebra K G)) (nat_lit 0) (@Zero.toOfNat0 (Matrix x10 x10 (MonoidAlgebra K G)) (@Matrix.zero x10 x10
     (MonoidAlgebra K G) (@AddZero.toZero (MonoidAlgebra K G) (@AddZeroClass.toAddZero (MonoidAlgebra K G) (@AddMonoid.toAddZeroClass (MonoidAlgebra K G) MonoidAlgebra.ring.toAddMonoid)))))) from (by
      rename_i qi1 qi2 qi3 qi4
      set_option backward.isDefEq.respectTransparency false in
      have q42 := fun (q12 : ShelfModel.Stage) => have q40 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 S q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q13
        (@Transfer.Prog.models_empty q12) q14 :); have q38 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q12 A q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q15 q17 q16 :);
        have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q18 :); have q37 := (fun (q20 : Reidx q12) (q21 : (i : ShelfModel.Sample) → Port (q13 (q20.run i)) (q15 (q20.run i))) (q22 : Rep q20.stage x q21) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q15 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q16 q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ A _ (fun i => q15 (q20.run i)) q23 (Rep.reidx q16 q20) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q24 :); have q36 := (fun
        (q26 : Reidx q20.stage) (q27 : (i : ShelfModel.Sample) → Matrix (q15 (q20.run (q26.run i))) (q15 (q20.run (q26.run i))) (MonoidAlgebra K G)) (q28 : @Rep q26.stage (opObj A K G) (fun i => Matrix (q15 (q20.run (q26.run i))) (q15
        (q20.run (q26.run i))) (MonoidAlgebra K G)) 0 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q13 (q20.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
        (Rep.reidx q14 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q15 (q20.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q16 q20) q26) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q21 (q26.run i)) q30 (@Rep.reidx _ _ _ x q21 q22 q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (opObj A K G) _ 0 _ q27 q31 q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q13 (q20.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q14 q20) q26) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q35 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) (opObj A K G) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) A) x) 0) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q13 (q20.run (q26.run i))⟩, q15 (q20.run (q26.run i))⟩, q21
        (q26.run i)⟩, q27 i⟩) q32 q34 :); (Transfer.doneBase q26.stage _ q35 :) :); (Transfer.discharge _ _ (opObj A K G) _ _ q25 q36 :) :); (Transfer.discharge _ _ (HP S A) _ _ q19 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q12 (Type 1) Type) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q40 :)
      have q46 := @HMatrix.instZeroEl._proof_1 A A (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q50 := @HMatrix.instZeroEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddZeroClass.toZero
      have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q57 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 A q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 q6 q5 :);
        have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q7 :); have q56 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Port (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i)) q43 (Rep.reidx q5 q9) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ q10 q44 q11 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ q46 _
        (@Transfer.Prog.models_push _ _ _ _ _ A _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9)) (Rep.reidx q5 q9)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj A K G) _ 0 _ (fun i => 0) q45 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q48 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _
        (@Transfer.Prog.models_push _ _ _ _ _ S _ _ q43 (Rep.reidx q3 q9)) :); have q54 := (fun (q52 : ShelfModel.Sample) => @q0 (q2 (q9.run q52)) (q4 (q9.run q52)) (q10 q52) :); have q55 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (inflate x 0) _ _ _ q49 q51) q54 :); (Transfer.doneBase q9.stage _ q55 :) :); (Transfer.discharge _ _ (HP S A) _ _ q8 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q59 :)
      exact Transfer.doneClose _ _ q61); rename_i qi3 qi4; clear S A x qi3 qi4 inflate_zero; intro S A x)
  exact x.vary_zero

@[simp] lemma inflate_add (M N : Op A K G) :
    inflate x (M + N) = inflate x M + inflate x N := by
  (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : Type}, ∀ (x14 : Port x12 x13), ∀ (x15 : Matrix x13 x13 (MonoidAlgebra K G)), ∀ (x16 : Matrix x13 x13 (MonoidAlgebra K G)), @Eq (Matrix x12 x12 (MonoidAlgebra K G)) (@Port.infM x12 x13
     (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@HAdd.hAdd (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (Matrix x13 x13 (MonoidAlgebra K G)) (@instHAdd (Matrix x13 x13
     (MonoidAlgebra K G)) (@Matrix.add x13 x13 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup (MonoidAlgebra K G)
     (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) x15 x16)) (@HAdd.hAdd (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G)) (Matrix x12 x12 (MonoidAlgebra K G))
     (@instHAdd (Matrix x12 x12 (MonoidAlgebra K G)) (@Matrix.add x12 x12 (MonoidAlgebra K G) (@AddCommMagma.toAdd (MonoidAlgebra K G) (@AddCommSemigroup.toAddCommMagma (MonoidAlgebra K G) (@AddCommMonoid.toAddCommSemigroup
     (MonoidAlgebra K G) (@Semiring.toAddCommMonoid (MonoidAlgebra K G) (@Ring.toSemiring (MonoidAlgebra K G) _))))))) (@Port.infM x12 x13 (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x15)
     (@Port.infM x12 x13 (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x16)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q13 := HP S A
      let q20 := opObj A K G
      let q50 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q58 := fun (q27 : ShelfModel.Stage) => have q56 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 S q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q28 (@Transfer.Prog.models_empty q27) q29 :);
        have q54 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q27 A q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q33 :); have q53 := (fun (q35 : Reidx q27) (q36 : (i : ShelfModel.Sample) → Port (q28 (q35.run i)) (q30 (q35.run i))) (q37 : Rep q35.stage x q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q35.run i)) q38 (Rep.reidx q31 q35) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q39 :); have q52 := (fun (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → Matrix (q30 (q35.run (q41.run i))) (q30 (q35.run
        (q41.run i))) (MonoidAlgebra K G)) (q43 : Rep q41.stage (M + N) q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q28 (q35.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx
        (Rep.reidx q29 q35) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q35.run (q41.run i))) q44 (Rep.reidx (Rep.reidx q31 q35) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q36 (q41.run i)) q45 (@Rep.reidx _ q13 _ x q36 q37 q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ (M + N) _ q42 q46 q43 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q28 (q35.run (q41.run i))) q44 (Rep.reidx (Rep.reidx q29 q35) q41) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q48 :); have q51 := (@Transfer.Prog.fits q41.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 q50 (M + N)) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q28 (q35.run (q41.run i))⟩, q30 (q35.run (q41.run i))⟩, q36 (q41.run i)⟩, q42 i⟩) q47 q49 :); (Transfer.doneBase q41.stage _ q51 :) :); (Transfer.discharge _ _ q20 _ _ q40 q52 :) :);
        (Transfer.discharge _ _ q13 _ _ q34 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q56 :)
      have q62 := @HMatrix.instAddEl._proof_1 A A (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd M N
      have q69 := @HMatrix.instAddEl._proof_1 S S (MonoidAlgebra K G) MonoidAlgebra.ring.toAddCommSemigroup.toAddCommMagma.toAdd (inflate x M) (inflate x N)
      have q100 := fun (q70 : ShelfModel.Stage) => have q98 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q70 S q71) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q71 (@Transfer.Prog.models_empty q70) q72 :);
        have q96 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q70 A q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q73 q75 q74 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q76 :); have q95 := (fun (q78 : Reidx q70) (q79 : (i : ShelfModel.Sample) → Port (q71 (q78.run i)) (q73 (q78.run i))) (q80 : Rep q78.stage x q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q73 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q74 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q73 (q78.run i)) q81 (Rep.reidx q74 q78) :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q82 :); have q94 := (fun (q84 : Reidx q78.stage) (q85 : (i : ShelfModel.Sample) → Matrix (q73 (q78.run (q84.run i))) (q73 (q78.run
        (q84.run i))) (MonoidAlgebra K G)) (q86 : Rep q84.stage M q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q78.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx
        (Rep.reidx q72 q78) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q73 (q78.run (q84.run i))) q87 (Rep.reidx (Rep.reidx q74 q78) q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q79 (q84.run i)) q88 (@Rep.reidx _ q13 _ x q79 q80 q84) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ q85 q89 q86 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q71 (q78.run (q84.run i))) q87 (Rep.reidx (Rep.reidx q72 q78) q84) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q91 :); have q93 := (@Transfer.Prog.fits q84.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 q50 M) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q71 (q78.run (q84.run i))⟩, q73 (q78.run (q84.run i))⟩, q79 (q84.run i)⟩, q85 i⟩) q90 q92 :); (Transfer.doneBase q84.stage _ q93 :) :); (Transfer.discharge _ _ q20 _ _ q83 q94 :) :);
        (Transfer.discharge _ _ q13 _ _ q77 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q70 (Type 1) Type) q98 :)
      let q103 := HMatrix S S (MonoidAlgebra K G)
      let q104 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) S
      have q136 := fun (q106 : ShelfModel.Stage) => have q134 := (fun (q107 : ShelfModel.Sample → Type) (q108 : Rep q106 S q107) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q107
        (@Transfer.Prog.models_empty q106) q108 :); have q132 := (fun (q109 : ShelfModel.Sample → Type) (q110 : Rep q106 A q109) => have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q109 q111 q110 :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q112 :); have q131 := (fun (q114 : Reidx q106) (q115 : (i : ShelfModel.Sample) → Port (q107 (q114.run i)) (q109 (q114.run i)))
        (q116 : Rep q114.stage x q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q109 (q114.run i)) (@Transfer.Prog.models_empty q114.stage) (Rep.reidx q110 q114) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q109 (q114.run i)) q117 (Rep.reidx q110 q114) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q118 :);
        have q130 := (fun (q120 : Reidx q114.stage) (q121 : (i : ShelfModel.Sample) → Matrix (q109 (q114.run (q120.run i))) (q109 (q114.run (q120.run i))) (MonoidAlgebra K G)) (q122 : Rep q120.stage N q121) =>
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q107 (q114.run (q120.run i))) (@Transfer.Prog.models_empty q120.stage) (Rep.reidx (Rep.reidx q108 q114) q120) :); have q124 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q109 (q114.run (q120.run i))) q123 (Rep.reidx (Rep.reidx q110 q114) q120) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q115 (q120.run i)) q124
        (@Rep.reidx _ q13 _ x q115 q116 q120) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ N _ q121 q125 q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q107 (q114.run (q120.run i))) q123 (Rep.reidx (Rep.reidx q108 q114) q120) :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q127 :);
        have q129 := (@Transfer.Prog.fits q120.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ =>
        Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 q50 N) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q107 (q114.run
        (q120.run i))⟩, q109 (q114.run (q120.run i))⟩, q115 (q120.run i)⟩, q121 i⟩) q126 q128 :); (Transfer.doneBase q120.stage _ q129 :) :); (Transfer.discharge _ _ q20 _ _ q119 q130 :) :); (Transfer.discharge _ _ q13 _ _ q113 q131 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q134 :)
      have q151 := fun (q1 : ShelfModel.Stage) => have q149 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q147 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q146 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q145 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q17.run i))) (q5 (q10.run (q17.run i))) (MonoidAlgebra K G))
        (q19 : Rep q17.stage M q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q6 q10) q17) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run i))) q21 (Rep.reidx (Rep.reidx q6 q10) q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q22 :); have q144 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q17.run (q24.run i)))) (q5 (q10.run (q17.run (q24.run i)))) (MonoidAlgebra K G))
        (q26 : Rep q24.stage N q25) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q17) q24) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q24.run i)))) q59 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q24) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q11 (q17.run (q24.run i))) q60 (@Rep.reidx _ q13 _ x _ (@Rep.reidx _ q13 _ x q11 q12 q17) q24) :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q24) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q5 (q10.run (q17.run (q24.run i)))) q63 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q17) q24) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (HMatrix A A
        (MonoidAlgebra K G)) _ M _ (fun i => q18 (q24.run i)) q64 (Rep.reidx q19 q24) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 (MonoidAlgebra K G)) (HMatrix A A (MonoidAlgebra K G)) _ N _ q25 q65 q26 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ (M + N) _ (fun i => q18 (q24.run i) + q25 i) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q66) :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q67 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ (@Transfer.Prog.models_push _ _ _ q20 q50 M _ _ q61
        (Rep.reidx q19 q24)) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q17.run (q24.run i)))) q59 (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q17) q24) :);
        have q105 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q103 q104 (inflate x M) (fun i => ⟨⟨PUnit.unit, q2 (q10.run (q17.run (q24.run i)))⟩, q2
        (q10.run (q17.run (q24.run i)))⟩) (fun i => Port.infM (q11 (q17.run (q24.run i))) (q18 (q24.run i))) q102 q101 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _
        (@Transfer.Prog.models_push _ _ _ q20 q50 N _ q25 q61 q26) :); have q138 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.2 ρ.1.2
        (MonoidAlgebra K G)) q103 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) q103 q104 (inflate x M)) (inflate x N) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q17.run
        (q24.run i)))⟩, q2 (q10.run (q17.run (q24.run i)))⟩, Port.infM (q11 (q17.run (q24.run i))) (q18 (q24.run i))⟩) (fun i => Port.infM (q11 (q17.run (q24.run i))) (q25 i)) q105 q137 :); have q139 := (Transfer.tr_eq _ _ (inflate x
        (M + N)) _ _ _ q68 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q138) :); have q142 := (fun (q140 : ShelfModel.Sample) => @q0 (q2 (q10.run (q17.run (q24.run q140)))) (q5 (q10.run (q17.run (q24.run q140)))) (q11 (q17.run (q24.run q140)))
        (q18 (q24.run q140)) (q25 q140) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q139 q142) :) :); (Transfer.discharge _ _ q20 _ _ q23 q144 :) :); (Transfer.discharge _ _ q20 _ _ q16 q145 :) :);
        (Transfer.discharge _ _ q13 _ _ q9 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q149 :)
      exact Transfer.doneClose _ _ q151); rename_i qc1 qc0; clear S A x qc1 qc0 inflate_add M N; intro S A x M N)
  exact x.vary_add ..

def inflateHom : Op A K G →+* Op S K G where
  toFun := inflate x
  map_mul' := inflate_mul x
  map_one' := inflate_one x
  map_zero' := inflate_zero x
  map_add' := inflate_add x

@[simp] lemma inflateHom_apply (M : Op A K G) : inflateHom x M = inflate x M := rfl

@[simp] lemma inflate_sub (M N : Op A K G) :
    inflate x (M - N) = inflate x M - inflate x N := map_sub (inflateHom x) M N

lemma inflate_sum {ι : Type*} (s : Finset ι) (M : ι → Op A K G) :
    inflate x (∑ i ∈ s, M i) = ∑ i ∈ s, inflate x (M i) := map_sum (inflateHom x) M s

lemma inflate_isUnit {M : Op A K G} (h : IsUnit M) : IsUnit (inflate x M) := h.map (inflateHom x)

@[simp] lemma inflate_scalar (c : Hy K) : inflate x (scalar c) = (scalar c : Op S K G) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Type}, ∀ (x13 : Port x11 x12), ∀ (capture : DecidableEq x12), ∀ (x15 : K), ∀ (x16 : DecidableEq x11), @Eq (Matrix x11 x11 (MonoidAlgebra K G)) (@Port.infM x11 x12
     (MonoidAlgebra K G) x13 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (Matrix.diagonal fun x => MonoidAlgebra.single 1 x15)) (Matrix.diagonal fun x => MonoidAlgebra.single 1 x15) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q40 := opObj A K G
      let q47 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q55 := fun (q23 : ShelfModel.Stage) => have q53 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q51 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 A q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q29 :); have q50 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → Port (q24 (q31.run i)) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q35 :); have q49 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run
        (q37.run i))) (MonoidAlgebra K G)) (q39 : Rep q37.stage (I := q40) (α := fun (i : ShelfModel.Sample) => Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run (q37.run i))) (MonoidAlgebra K G)) (scalar c) q38) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q25 q31) q37) :); have q42 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run (q37.run i))) q41 (Rep.reidx (Rep.reidx q27 q31) q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q32 (q37.run i)) q42
        (@Rep.reidx _ _ _ x q32 q33 q37) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q40 _ (scalar c) _ q38 q43 q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q24 (q31.run (q37.run i))) q41 (Rep.reidx (Rep.reidx q25 q31) q37) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q45 :); have q48 := (@Transfer.Prog.fits q37.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q40 q47 (scalar c)) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q24 (q31.run (q37.run i))⟩, q26 (q31.run (q37.run i))⟩, q32
        (q37.run i)⟩, q38 i⟩) q44 q46 :); (Transfer.doneBase q37.stage _ q48 :) :); (Transfer.discharge _ _ q40 _ _ q36 q49 :) :); (Transfer.discharge _ _ (HP S A) _ _ q30 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23
        (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q53 :)
      have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q76 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q75 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q73 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q5
        (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q10.run (q13.run i)))) idxDec q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
        q2 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q10) q13) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q18 :); have q71 := (fun (q16 : ShelfModel.Sample → K)
        (q17 : Rep q13.stage c q16) => have q70 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → DecidableEq (q2 (q10.run (q13.run (q20.run i))))) (q22 : Rep q20.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) =>
        DecidableEq (q2 (q10.run (q13.run (q20.run i))))) idxDec q21) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q10) q13) q20) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q20.run i)))) q56 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q20) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q13.run (q20.run i))) q57 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q20) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (@scalar._proof_1 A K G qi1 qi2 qi4 c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q20.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q20)) (@Rep.reidx _ _ _ _ q14 q15 q20)) (@Rep.reidx _ _ _ c q16 q17 q20)) :); have q60 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q40 q47 (scalar c) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q20.run i)))⟩, q5 (q10.run (q13.run (q20.run i)))⟩, q11
        (q13.run (q20.run i))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single 1 (q16 (q20.run i))) q58 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q60 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q21 q56 q22 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => K) (fixed K) _ c _ (fun i => q16 (q20.run i)) q62 (Rep.reidx q17 q20) :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@scalar._proof_1 S K G qi1 qi2 qi3 c) _ q63 :); have q65 := (Transfer.tr_eq _ _ (inflate x (scalar c)) (scalar c) _ _ q61 q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2
        (q10.run (q13.run (q20.run q66)))) (q5 (q10.run (q13.run (q20.run q66)))) (q11 (q13.run (q20.run q66))) (q14 (q20.run q66)) (q16 (q20.run q66)) (q21 q66) :); (Transfer.doneBase q20.stage _ (Transfer.finish _ _ q65 q68) :) :);
        (Transfer.discharge _ _ (DecEqObj S) _ _ q19 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type K) q71 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q73 :) :); (Transfer.discharge _ _ (HP S A) _ _ q9 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 (Type 1) Type) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :)
      exact Transfer.doneClose _ _ q80); rename_i qc1 qc0; clear S A x qc1 qc0 inflate_scalar c; intro S A x capture c capture)
  exact x.vary_diagonal _

@[simp] lemma inflate_gate (g : G) : inflate x (gate g) = (gate g : Op S K G) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Type}, ∀ (x13 : Port x11 x12), ∀ (capture : DecidableEq x12), ∀ (x15 : DecidableEq x11), @Eq (Matrix x11 x11 (MonoidAlgebra K G)) (@Port.infM x11 x12
     (MonoidAlgebra K G) x13 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (Matrix.diagonal fun x => MonoidAlgebra.single g 1)) (Matrix.diagonal fun x => MonoidAlgebra.single g 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q38 := opObj A K G
      let q45 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty S) A) x
      have q53 := fun (q21 : ShelfModel.Stage) => have q51 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q21 S q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q22 (@Transfer.Prog.models_empty q21) q23 :);
        have q49 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q21 A q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q24 q26 q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q27 :); have q48 := (fun (q29 : Reidx q21) (q30 : (i : ShelfModel.Sample) → Port (q22 (q29.run i)) (q24 (q29.run i))) (q31 : Rep q29.stage x q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q24 (q29.run i)) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q25 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run i)) q32 (Rep.reidx q25 q29) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q33 :); have q47 := (fun (q35 : Reidx q29.stage) (q36 : (i : ShelfModel.Sample) → Matrix (q24 (q29.run (q35.run i))) (q24 (q29.run
        (q35.run i))) (MonoidAlgebra K G)) (q37 : Rep q35.stage (I := q38) (α := fun (i : ShelfModel.Sample) => Matrix (q24 (q29.run (q35.run i))) (q24 (q29.run (q35.run i))) (MonoidAlgebra K G)) (gate g) q36) =>
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q22 (q29.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q23 q29) q35) :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q24 (q29.run (q35.run i))) q39 (Rep.reidx (Rep.reidx q25 q29) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q30 (q35.run i)) q40
        (@Rep.reidx _ _ _ x q30 q31 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q38 _ (gate g) _ q36 q41 q37 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q22 (q29.run (q35.run i))) q39 (Rep.reidx (Rep.reidx q23 q29) q35) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q43 :); have q46 := (@Transfer.Prog.fits q35.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q38 q45 (gate g)) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q22 (q29.run (q35.run i))⟩, q24 (q29.run (q35.run i))⟩, q30
        (q35.run i)⟩, q36 i⟩) q42 q44 :); (Transfer.doneBase q35.stage _ q46 :) :); (Transfer.discharge _ _ q38 _ _ q34 q47 :) :); (Transfer.discharge _ _ (HP S A) _ _ q28 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21
        (Type 1) Type) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 1) Type) q51 :)
      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q71 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q70 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q68 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q5
        (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q10.run (q13.run i)))) idxDec q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i =>
        q2 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q3 q10) q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q16 :); have q67 := (fun (q18 : Reidx q13.stage)
        (q19 : (i : ShelfModel.Sample) → DecidableEq (q2 (q10.run (q13.run (q18.run i))))) (q20 : Rep q18.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q10.run (q13.run (q18.run i))))) idxDec q19) =>
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q18) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q18.run i)))) q54 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q18) :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q13.run (q18.run i))) q55 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q18) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@gate._proof_1 A K G qi1 qi2 qi4 g) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q13) q18)) (@Rep.reidx _ _ _ _ q14 q15 q18)) :);
        have q58 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q38 q45 (gate g) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run
        (q18.run i)))⟩, q5 (q10.run (q13.run (q18.run i)))⟩, q11 (q13.run (q18.run i))⟩) (fun i => Matrix.diagonal fun x => MonoidAlgebra.single g 1) q56 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q53) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q19 q54 q20 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
        (@gate._proof_1 S K G qi1 qi2 qi3 g) _ q60 :); have q62 := (Transfer.tr_eq _ _ (inflate x (gate g)) (gate g) _ _ q59 q61 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2 (q10.run (q13.run (q18.run q63)))) (q5 (q10.run
        (q13.run (q18.run q63)))) (q11 (q13.run (q18.run q63))) (q14 (q18.run q63)) (q19 q63) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q62 q65) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q17 q67 :) :);
        (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q68 :) :);
        (Transfer.discharge _ _ (HP S A) _ _ q9 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q73 :)
      exact Transfer.doneClose _ _ q75); rename_i qc1 qc0; clear S A x qc1 qc0 inflate_gate; intro S A x capture capture)
  exact x.vary_diagonal _

@[simp] lemma inflate_mask (p : IPred A) :
    inflate x (mask p) = (mask (icomp p (hpGet x)) : Op S K G) := by
  (suffices q0 : ∀ {x11 : Type}, ∀ {x12 : Type}, ∀ (x13 : Port x11 x12), ∀ (capture : DecidableEq x12), ∀ (x15 : x12 → Prop), ∀ (x16 : DecidableEq x11), @Eq (Matrix x11 x11 (MonoidAlgebra K G)) (@Port.infM x11 x12
     (MonoidAlgebra K G) x13 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@Matrix.diagonal x12 (MonoidAlgebra K G) _ _ (fun (i : x12) => @ite (MonoidAlgebra K G) (x15 i) (Classical.propDecidable (x15 i)) 1 0)))
     (@Matrix.diagonal x11 (MonoidAlgebra K G) _ _ (fun (i : x11) => @ite (MonoidAlgebra K G) ((x15 ∘ x13.get) i) (Classical.propDecidable ((x15 ∘ x13.get) i)) 1 0)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q44 := opObj A K G
      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A
      let q52 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) q51 x
      have q60 := fun (q27 : ShelfModel.Stage) => have q58 := (fun (q28 : ShelfModel.Sample → Type) (q29 : Rep q27 S q28) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q28 (@Transfer.Prog.models_empty q27) q29 :);
        have q56 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q27 A q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q30 q32 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q33 :); have q55 := (fun (q35 : Reidx q27) (q36 : (i : ShelfModel.Sample) → Port (q28 (q35.run i)) (q30 (q35.run i))) (q37 : Rep q35.stage x q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q30 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q31 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q30 (q35.run i)) q38 (Rep.reidx q31 q35) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q39 :); have q54 := (fun (q41 : Reidx q35.stage) (q42 : (i : ShelfModel.Sample) → Matrix (q30 (q35.run (q41.run i))) (q30 (q35.run
        (q41.run i))) (MonoidAlgebra K G)) (q43 : Rep q41.stage (I := q44) (α := fun (i : ShelfModel.Sample) => Matrix (q30 (q35.run (q41.run i))) (q30 (q35.run (q41.run i))) (MonoidAlgebra K G)) (mask p) q42) =>
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q28 (q35.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q29 q35) q41) :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q30 (q35.run (q41.run i))) q45 (Rep.reidx (Rep.reidx q31 q35) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q36 (q41.run i)) q46
        (@Rep.reidx _ _ _ x q36 q37 q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q44 _ (mask p) _ q42 q47 q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q28 (q35.run (q41.run i))) q45 (Rep.reidx (Rep.reidx q29 q35) q41) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q49 :); have q53 := (@Transfer.Prog.fits q41.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q44 q52 (mask p)) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q28 (q35.run (q41.run i))⟩, q30 (q35.run (q41.run i))⟩, q36
        (q41.run i)⟩, q42 i⟩) q48 q50 :); (Transfer.doneBase q41.stage _ q53 :) :); (Transfer.discharge _ _ q44 _ _ q40 q54 :) :); (Transfer.discharge _ _ (HP S A) _ _ q34 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27
        (Type 1) Type) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 1) Type) q58 :)
      have q73 := @mask._proof_1 S K G qi1 qi2 qi3 (icomp p (hpGet x))
      have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q92 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q91 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q89 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → DecidableEq (q5
        (q10.run (q13.run i)))) (q15 : Rep q13.stage (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q5 (q10.run (q13.run i)))) idxDec q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
        q5 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q6 q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q16
        (@Transfer.tr_std q13.stage Type Prop) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q88 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → q5 (q10.run (q13.run
        (q19.run i))) → Prop) (q21 : Rep q19.stage p q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q10) q13) q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => DecidableEq ρ.2) _ _ q22 :); have q87 := (fun (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → DecidableEq (q2 (q10.run (q13.run (q19.run
        (q24.run i)))))) (q26 : Rep q24.stage (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q10.run (q13.run (q19.run (q24.run i)))))) idxDec q25) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q13) q19) q24 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q13) q19) q24 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q13.run (q19.run
        (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q24.run i))))) q63 q61 :); have q65 := (Rep.reidx
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q19) q24 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q11 (q13.run (q19.run (q24.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q13.run (q19.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q61 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        DecidableEq ρ.2) (DecEqObj A) _ idxDec _ (fun i => q14 (q19.run (q24.run i))) q67 (Rep.reidx (Rep.reidx q15 q19) q24) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Prop) (IPred A) _ p _ (fun i => q20
        (q24.run i)) q68 (Rep.reidx q21 q24) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@mask._proof_1 A K G qi1 qi2 qi4 p) _ q69 :); have q71 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q44 q52 (mask p) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q24.run i))))⟩, q5 (q10.run (q13.run (q19.run
        (q24.run i))))⟩, q11 (q13.run (q19.run (q24.run i)))⟩) (fun (i : ShelfModel.Sample) => @Matrix.diagonal (q5 (q10.run (q13.run (q19.run (q24.run i))))) (MonoidAlgebra K G) _ _ (fun (x53 : q5 (q10.run (q13.run (q19.run
        (q24.run i))))) => @ite (MonoidAlgebra K G) (q20 (q24.run i) x53) (Classical.propDecidable (q20 (q24.run i) x53)) 1 0)) q66 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q71 :);
        have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 S A x) _ q66 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Prop) _ (fun i => Prop) q64 (@Transfer.tr_std q24.stage Type Prop) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) _ p _ (fun i => q20 (q24.run i)) q75 (Rep.reidx q21 q24) :); have q77 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr S A) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop))
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 q51 (fixed Prop)) p) (hpGet x) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q10.run (q13.run (q19.run (q24.run i))))⟩, q5 (q10.run (q13.run (q19.run
        (q24.run i))))⟩, Prop⟩, q20 (q24.run i)⟩) (fun i => (q11 (q13.run (q19.run (q24.run i)))).get) q76 q74 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 S A (fixed Prop) p (hpGet x)) _ q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ q25 q63 q26 :); have q80 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → Prop)
        (IPred S) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxDec) (icomp p (hpGet x)) (fun i => ⟨⟨PUnit.unit, q2 (q10.run
        (q13.run (q19.run (q24.run i))))⟩, q25 i⟩) (fun i => q20 (q24.run i) ∘ (q11 (q13.run (q19.run (q24.run i)))).get) q79 q78 :); have q81 := (Transfer.tr_eq _ _ (inflate x (mask p)) (mask (icomp p (hpGet x))) _ _ q72
        (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q80) :); have q85 := (fun (q82 : ShelfModel.Sample) => let q83 := (q13.run (q19.run (q24.run q82)) :); (@q0 (q2 (q10.run q83)) (q5 (q10.run q83)) (q11 q83) (q14 (q19.run (q24.run q82))) (q20
        (q24.run q82)) (q25 q82) :) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q81 q85) :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ q23 q87 :) :); (Transfer.discharge _ _ (IPred A) _ _ q18 q88 :) :); (Transfer.discharge _ _
        (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q5 q6 q10))) q89 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q9 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q94 :)
      exact Transfer.doneClose _ _ q96); rename_i qc1 qc0; clear S A x qc1 qc0 inflate_mask p; intro S A x capture p capture)
  exact x.vary_diagonal _

@[simp] lemma inflate_rat [Nonempty S] (M : Op A K G) :
    (inflate x M).Rat n ↔ M.Rat n := by
  unfold Rat
  simp_rw [← inflate_scalar x, ← inflate_mul, inflate_good]

lemma rawRank_inflate (M : Op A K G) :
    (inflate x M).rawRank * hcard A = M.rawRank * hcard S := by
  have h := matrix_inflate x M
  (suffices q0 : ∀ {x12 : Type}, ∀ {x13 : Type}, ∀ (x14 : Port x12 x13), ∀ (x15 : Matrix x13 x13 (MonoidAlgebra K G)), (@Eq (Matrix x12 x12 K) (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@Port.infM x12 x13
     (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x15) (fun a => DFunLike.coe a.coeff 1)) (Port.infM x14 (Matrix.map x15 fun a =>
     DFunLike.coe a.coeff 1))) → ∀ (capture : Fintype x12), ∀ (x18 : Fintype x13), @Eq ℕ (@HMul.hMul ℕ ℕ ℕ _ (@Matrix.rank x12 x12 K _ _ (@Matrix.map x12 x12 (MonoidAlgebra K G) K (@Port.infM x12 x13
     (MonoidAlgebra K G) x14 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x15) (fun a => DFunLike.coe a.coeff 1))) (Nat.card x13)) (Matrix.rank (Matrix.map x15 fun a => DFunLike.coe a.coeff 1) * Nat.card x12) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q13 := HP S A
      let q20 := opObj A K G
      let q21 := inflate x M
      let q46 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      let q47 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q46 A) x
      have q55 := fun (q23 : ShelfModel.Stage) => have q53 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 S q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q24 (@Transfer.Prog.models_empty q23) q25 :);
        have q51 := (fun (q26 : ShelfModel.Sample → Type) (q27 : Rep q23 A q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q26 q28 q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q29 :); have q50 := (fun (q31 : Reidx q23) (q32 : (i : ShelfModel.Sample) → Port (q24 (q31.run i)) (q26 (q31.run i))) (q33 : Rep q31.stage x q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q26 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q27 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run i)) q34 (Rep.reidx q27 q31) :);
        have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q35 :); have q49 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Matrix (q26 (q31.run (q37.run i))) (q26 (q31.run
        (q37.run i))) (MonoidAlgebra K G)) (q39 : Rep q37.stage M q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx
        (Rep.reidx q25 q31) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q26 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q27 q31) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q32 (q37.run i)) q41 (@Rep.reidx _ q13 _ x q32 q33 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ q38 q42 q39 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q24 (q31.run (q37.run i))) q40 (Rep.reidx (Rep.reidx q25 q31) q37) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q44 :); have q48 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 q47 M) (opObj S K G) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q24 (q31.run (q37.run i))⟩, q26 (q31.run (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q43 q45 :); (Transfer.doneBase q37.stage _ q48 :) :); (Transfer.discharge _ _ q20 _ _ q36 q49 :) :);
        (Transfer.discharge _ _ q13 _ _ q30 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q53 :)
      have q93 := fun (q62 : ShelfModel.Stage) => have q91 := (fun (q63 : ShelfModel.Sample → Type) (q64 : Rep q62 S q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q63 (@Transfer.Prog.models_empty q62) q64 :);
        have q89 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q62 A q65) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q65 q67 q66 :); have q69 := (@Transfer.Prog.rep_readType q62
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q46 A) (fun i => ⟨⟨PUnit.unit, q63 i⟩, q65 i⟩) q68 :); have q88 := (fun (q70 : Reidx q62)
        (q71 : (i : ShelfModel.Sample) → Port (q63 (q70.run i)) (q65 (q70.run i))) (q72 : Rep q70.stage x q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q65 (q70.run i))
        (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q66 q70) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q65 (q70.run i)) q73 (Rep.reidx q66 q70) :); have q75 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q74 :); have q86 := (fun (q76 : Reidx q70.stage) (q77 : (i : ShelfModel.Sample) → Matrix (q65 (q70.run (q76.run i))) (q65 (q70.run (q76.run i))) K) (q78 : Rep q76.stage (matrix M) q77) =>
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q63 (q70.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q64 q70) q76) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q65 (q70.run (q76.run i))) q79 (Rep.reidx (Rep.reidx q66 q70) q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q71 (q76.run i)) q80
        (@Rep.reidx _ q13 _ x q71 q72 q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) _ (matrix M) _ q77 q81 q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q63 (q70.run (q76.run i))) q79 (Rep.reidx (Rep.reidx q64 q70) q76) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 K) _ _ q83 :); have q85 := (@Transfer.Prog.fits q76.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 K) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) q47 (matrix M)) (HMatrix S S K) (fun i => ⟨⟨⟨⟨PUnit.unit, q63 (q70.run (q76.run i))⟩, q65 (q70.run (q76.run i))⟩, q71
        (q76.run i)⟩, q77 i⟩) q82 q84 :); (Transfer.doneBase q76.stage _ q85 :) :); (Transfer.discharge _ _ (HMatrix A A K) _ _ q75 q86 :) :); (Transfer.discharge _ _ q13 _ _ q69 q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q62 (Type 1) Type) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62 (Type 1) Type) q91 :)
      have q109 := @instMulHy._proof_1 ℕ instMulNat (rawRank q21) (hcard A)
      have q122 := @instMulHy._proof_1 ℕ instMulNat (rawRank M) (hcard S)
      have q146 := fun (q1 : ShelfModel.Stage) => have q144 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q142 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 A q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q8 :);
        have q141 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Port (q2 (q10.run i)) (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q15 :); have q140 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Matrix (q5 (q10.run (q17.run i))) (q5 (q10.run (q17.run i))) (MonoidAlgebra K G))
        (q19 : Rep q17.stage M q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q10) q17) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run i))) q22 (Rep.reidx (Rep.reidx q6 q10) q17) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i =>
        q11 (q17.run i)) q56 (Rep.reidx q12 q17) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ q18 q57 q19 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q55) _ q58 :); have q60 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra K G)) (opObj S K G) q46 q21 (fun i => ⟨PUnit.unit, q2 (q10.run (q17.run i))⟩)
        (fun i => Port.infM (q11 (q17.run i)) (q18 i)) q22 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@matrix._proof_1 S K G qi1 qi2 q21) _ q60 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
        (@matrix._proof_1 A K G qi1 qi2 M) _ (@Transfer.Prog.models_push _ _ _ q20 _ M _ q18 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q6 q10) q17)) q19) :);
        have q95 := (@Transfer.Prog.models_push q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 K) (HMatrix A A K) q47 (matrix M) (fun i => ⟨⟨⟨PUnit.unit, q2 (q10.run (q17.run i))⟩, q5
        (q10.run (q17.run i))⟩, q11 (q17.run i)⟩) (fun i => Matrix.map (q18 i) fun a => DFunLike.coe a.coeff 1) q57 q94 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q95 :); have q97 := (Transfer.tr_eq _ _
        (matrix q21) (hpInflate x (matrix M)) _ _ q61 q96 :); have q139 := (fun (q98 : Reidx q17.stage) (q99 : ∀ (i : ShelfModel.Sample), (Matrix.map (Port.infM (q11 (q17.run (q98.run i))) (q18 (q98.run i))) fun a =>
        DFunLike.coe a.coeff 1) = Port.infM (q11 (q17.run (q98.run i))) (Matrix.map (q18 (q98.run i)) fun a => DFunLike.coe a.coeff 1)) => have q137 := (fun (q100 : Reidx q98.stage) (q101 : (i : ShelfModel.Sample) → Fintype (q2 (q10.run
        (q17.run (q98.run (q100.run i)))))) (q102 : Rep q100.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q10.run (q17.run (q98.run (q100.run i)))))) idxFin q101) => have q103 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q10) q17) q98) q100 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q98.run (q100.run i))))) (@Transfer.Prog.models_empty q100.stage) q103 :);
        have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Fintype ρ.2) _ _ q104 :); have q136 := (fun (q106 : Reidx q100.stage) (q107 : (i : ShelfModel.Sample) → Fintype (q5 (q10.run (q17.run (q98.run (q100.run (q106.run i)))))))
        (q108 : Rep q106.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q5 (q10.run (q17.run (q98.run (q100.run (q106.run i))))))) idxFin q107) => have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _
        (fun i => q2 (q10.run (q17.run (q98.run (q100.run (q106.run i)))))) (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx
        (Rep.reidx q3 q10) q17) q98) q100) q106) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q101 (q106.run i)) q110 (@Rep.reidx _ _ _ _ q101 q102 q106) :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q98.run (q100.run (q106.run i)))))) q110 (@Rep.reidx _ q4 _ A _ q103 q106) :); have q113 := (Rep.reidx (@Rep.reidx _ q13 _ x _
        (@Rep.reidx _ q13 _ x _ (Rep.reidx q12 q17) q98) q100) q106 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q13 _ x _ (fun i => q11 (q17.run (q98.run (q100.run (q106.run i))))) q112 q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ (fun i => q18 (q98.run (q100.run (q106.run i)))) q114 (@Rep.reidx _ q20 _ M _ (@Rep.reidx _ q20 _ M _
        (@Rep.reidx _ q20 _ M q18 q19 q98) q100) q106) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q115 :); have q117 := (@Transfer.Prog.models_push q106.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) q46 idxFin) q21 (fun i => ⟨⟨PUnit.unit, q2
        (q10.run (q17.run (q98.run (q100.run (q106.run i)))))⟩, q101 (q106.run i)⟩) (fun i => Port.infM (q11 (q17.run (q98.run (q100.run (q106.run i))))) (q18 (q98.run (q100.run (q106.run i))))) q111 q116 :);
        have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 S K G qi1 qi2 qi3 q21) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank q21) _ (fun i => Matrix.rank (Matrix.map (Port.infM (q11
        (q17.run (q98.run (q100.run (q106.run i))))) (q18 (q98.run (q100.run (q106.run i))))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q106.stage) q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 A) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ A _ q103 q106)) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard A) _ (fun i => Nat.card (q5 (q10.run (q17.run (q98.run (q100.run (q106.run i))))))) q119 q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q5 (q10.run (q17.run (q98.run (q100.run
        (q106.run i)))))) (@Transfer.Prog.models_empty q106.stage) (@Rep.reidx _ q4 _ A _ q103 q106) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ q107 q123 q108 :); have q125 := (Rep.reidx
        (@Rep.reidx _ q20 _ M _ (@Rep.reidx _ q20 _ M q18 q19 q98) q100) q106 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q20 _ M _ (fun i => q18 (q98.run (q100.run
        (q106.run i)))) q124 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 A K G qi1 qi2 qi4 M) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank M) _ (fun i => Matrix.rank
        (Matrix.map (q18 (q98.run (q100.run (q106.run i)))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q106.stage) q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q110 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard S) _ (fun i => Nat.card (q2 (q10.run (q17.run (q98.run (q100.run (q106.run i))))))) q128 q129 :); have q131 := (Transfer.tr_eq _ _ _ _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q121) (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q130) :); have q134 := (fun (q132 : ShelfModel.Sample) => q0 _ _ (q99 (q100.run (q106.run q132))) (q101 (q106.run q132)) (q107 q132) :);
        (Transfer.doneBase q106.stage _ (Transfer.finish _ _ q131 q134) :) :); (Transfer.discharge _ _ (FintObj A) _ _ q105 q136 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ q46 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q10) q17) q98))) q137 :) :); (Transfer.dischargeProof _ _ _ h _ q97 q139 :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q140 :) :); (Transfer.discharge _ _ q13 _ _ q9 q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q142 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q144 :)
      exact Transfer.doneClose _ _ q146); rename_i qc1 qc0; clear S A x qc1 qc0 rawRank_inflate M h; intro S A x M h capture capture)
  rw [h]
  exact x.rank_infM _


@[simp] lemma rank_inflate [hs : Nonempty S] (M : Op A K G) :
    (inflate x M).rank = M.rank := by
  unfold rank
  congr 1
  have h := rawRank_inflate x M
  (suffices q0 : ∀ {x13 : Type}, ∀ [x14 : Nonempty x13], ∀ (capture : Fintype x13), ∀ {x16 : Type}, ∀ (x17 : Port x13 x16), ∀ (x18 : Matrix x16 x16 (MonoidAlgebra K G)), ∀ (x19 : Fintype x16), (@Eq ℕ (@HMul.hMul ℕ ℕ ℕ _
     (@Matrix.rank x13 x13 K _ _ (@Matrix.map x13 x13 (MonoidAlgebra K G) K (@Port.infM x13 x16 (MonoidAlgebra K G) x17 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x18) (fun a => DFunLike.coe a.coeff 1))) (Nat.card x16))
     (Matrix.rank (Matrix.map x18 fun a => DFunLike.coe a.coeff 1) * Nat.card x13)) → @Eq ℝ (@HDiv.hDiv ℝ ℝ ℝ _ (@Nat.cast ℝ _ (@Matrix.rank x13 x13 K _ _ (@Matrix.map x13 x13 (MonoidAlgebra K G) K (@Port.infM x13 x16
     (MonoidAlgebra K G) x17 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero x18) (fun a => DFunLike.coe a.coeff 1)))) (Nat.cast (Nat.card x13))) (Nat.cast (Matrix.rank (Matrix.map x18 fun a => DFunLike.coe a.coeff 1)) / Nat.cast
     (Nat.card x16)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 := GermKit.U.standard Type
      let q24 := opObj A K G
      let q28 := rawRank (inflate x M)
      have q29 := @rawRank._proof_1 S K G qi1 qi2 qi3 (inflate x M)
      have q62 := fun (q32 : ShelfModel.Stage) => have q60 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 S q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q33 (@Transfer.Prog.models_empty q32) q34 :);
        have q58 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q32 A q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q35 q37 q36 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q38 :); have q57 := (fun (q40 : Reidx q32) (q41 : (i : ShelfModel.Sample) → Port (q33 (q40.run i)) (q35 (q40.run i))) (q42 : Rep q40.stage x q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q35 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q36 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q35 (q40.run i)) q43 (Rep.reidx q36 q40) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q44 :); have q56 := (fun (q46 : Reidx q40.stage) (q47 : (i : ShelfModel.Sample) → Matrix (q35 (q40.run (q46.run i))) (q35 (q40.run
        (q46.run i))) (MonoidAlgebra K G)) (q48 : Rep q46.stage M q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q33 (q40.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
        (Rep.reidx q34 q40) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q35 (q40.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q36 q40) q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q41 (q46.run i)) q50 (@Rep.reidx _ _ _ x q41 q42 q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q24 _ M _ q47 q51 q48 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q33 (q40.run (q46.run i))) q49 (Rep.reidx (Rep.reidx q34 q40) q46) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q53 :); have q55 := (@Transfer.Prog.fits q46.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q24 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) A) x) M) (opObj S K G)
        (fun i => ⟨⟨⟨⟨PUnit.unit, q33 (q40.run (q46.run i))⟩, q35 (q40.run (q46.run i))⟩, q41 (q46.run i)⟩, q47 i⟩) q52 q54 :); (Transfer.doneBase q46.stage _ q55 :) :); (Transfer.discharge _ _ q24 _ _ q45 q56 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q39 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q60 :)
      let q68 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2) (FintObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S) idxFin
      have q75 := @instMulHy._proof_1 ℕ instMulNat (rawRank M) (hcard S)
      have q85 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast q28) (hnatCast (hcard S))
      have q101 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hnatCast (rawRank M)) (hnatCast (hcard A))
      have q102 := @hnatCast._proof_1 ℝ Real.instNatCast (rawRank M)
      have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q122 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) => have q120 := (fun
        (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Fintype (q2 (q5.run (q7.run i)))) (q9 : Rep q7.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q5.run (q7.run i)))) idxFin q8) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q118 := (fun (q10 : ShelfModel.Sample → Type)
        (q11 : Rep q7.stage A q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q10 q12 q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q13 :); have q117 := (fun (q15 : Reidx q7.stage)
        (q16 : (i : ShelfModel.Sample) → Port (q2 (q5.run (q7.run (q15.run i)))) (q10 (q15.run i))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q10 (q15.run i))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q11 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q10 (q15.run i)) q18 (Rep.reidx q11 q15) :); have q20 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q19 :); have q116 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Matrix (q10 (q15.run (q21.run i))) (q10 (q15.run (q21.run i))) (MonoidAlgebra K G))
        (q23 : Rep q21.stage M q22) => have q114 := (fun (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → Fintype (q10 (q15.run (q21.run (q25.run i))))) (q27 : Rep q25.stage (I := FintObj A) (α := fun (i : ShelfModel.Sample) =>
        Fintype (q10 (q15.run (q21.run (q25.run i))))) idxFin q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q7.run (q15.run (q21.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage)
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q5) q7) q15) q21) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q8 (q15.run
        (q21.run (q25.run i)))) q30 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q15) q21) q25) :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q15) q21) q25 :); have q64 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ A _ (fun i => q10 (q15.run (q21.run (q25.run i)))) q30 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q16 (q21.run (q25.run i))) q64 (Rep.reidx
        (@Rep.reidx _ _ _ x q16 q17 q21) q25) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q24 _ M _ (fun i => q22 (q25.run i)) q65 (@Rep.reidx _ q24 _ M q22 q23 q25) :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q66 :); have q69 := (@Transfer.Prog.models_push q25.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G))
        (opObj S K G) q68 (inflate x M) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q15.run (q21.run (q25.run i)))))⟩, q8 (q15.run (q21.run (q25.run i)))⟩) (fun i => Port.infM (q16 (q21.run (q25.run i))) (q22 (q25.run i))) q31 q67 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => Matrix.rank (Matrix.map (Port.infM (q16 (q21.run (q25.run i))) (q22 (q25.run i))) fun a => DFunLike.coe a.coeff 1))
        (@Transfer.Prog.models_empty q25.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q69) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q10 (q15.run (q21.run (q25.run i))))
        (@Transfer.Prog.models_empty q25.stage) q63 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard A) _ (fun i => Nat.card (q10
        (q15.run (q21.run (q25.run i))))) q70 q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q28 (hcard A)) _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2)
        (FintObj A) _ idxFin _ q26 q71 q27 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q24 _ M _ (fun i => q22 (q25.run i)) q76 (Rep.reidx q23 q25) :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 A K G qi1 qi2 qi4 M) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank M) _ (fun i => Matrix.rank (Matrix.map (q22 (q25.run i))
        fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q25.stage) q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 S) _ q30 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard S) _ (fun i => Nat.card (q2 (q5.run (q7.run (q15.run (q21.run (q25.run i))))))) q79 q80 :); have q82 := (Transfer.tr_eq _ _ _ _ _ _ q74 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q81) :); have q113 := (fun
        (q83 : Reidx q25.stage) (q84 : ∀ (i : ShelfModel.Sample), Matrix.rank (Matrix.map (Port.infM (q16 (q21.run (q25.run (q83.run i)))) (q22 (q25.run (q83.run i)))) fun a => DFunLike.coe a.coeff 1) * Nat.card (q10 (q15.run (q21.run
        (q25.run (q83.run i))))) = Matrix.rank (Matrix.map (q22 (q25.run (q83.run i))) fun a => DFunLike.coe a.coeff 1) * Nat.card (q2 (q5.run (q7.run (q15.run (q21.run (q25.run (q83.run i)))))))) => have q86 := (Rep.reidx
        (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q3 q5) q7) q15) q21) q25) q83 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q2 (q5.run (q7.run (q15.run
        (q21.run (q25.run (q83.run i))))))) (@Transfer.Prog.models_empty q83.stage) q86 :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q8 q9 q15) q21) q25) q83 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj S) _ idxFin _ (fun i => q8 (q15.run (q21.run (q25.run (q83.run i))))) q87 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i =>
        q10 (q15.run (q21.run (q25.run (q83.run i))))) q87 (Rep.reidx q63 q83) :); have q91 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ x q16 q17 q21) q25) q83 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2)
        (HP S A) _ x _ (fun i => q16 (q21.run (q25.run (q83.run i)))) q90 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q24 _ M _ (fun i => q22 (q25.run (q83.run i))) q92 (Rep.reidx
        (Rep.reidx q23 q25) q83) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q93 :); have q95 := (@Transfer.Prog.models_push q83.stage ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (opObj S K G) q68 (inflate x M) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q15.run (q21.run (q25.run (q83.run i))))))⟩, q8 (q15.run (q21.run (q25.run (q83.run i))))⟩) (fun i => Port.infM (q16
        (q21.run (q25.run (q83.run i)))) (q22 (q25.run (q83.run i)))) q89 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => Matrix.rank (Matrix.map (Port.infM (q16 (q21.run (q25.run (q83.run i))))
        (q22 (q25.run (q83.run i)))) fun a => DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q95) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q28) _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q28) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (Port.infM (q16 (q21.run (q25.run (q83.run i))))
        (q22 (q25.run (q83.run i)))) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q83.stage) q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard S)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 S) _ q87)) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (hnatCast (hcard S)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run (q15.run (q21.run (q25.run (q83.run i))))))))) q98 q99 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@rawRank._proof_1 A K G qi1 qi2 qi4 M) _
        (@Transfer.Prog.models_push _ _ _ q24 _ M _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q63 q83))
        (@Rep.reidx _ _ _ _ q26 q27 q83)) (Rep.reidx (Rep.reidx q23 q25) q83)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (rawRank M) _ (fun i => Matrix.rank (Matrix.map (q22 (q25.run (q83.run i))) fun a =>
        DFunLike.coe a.coeff 1)) (@Transfer.Prog.models_empty q83.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (rawRank M)) _ (fun i => Nat.cast (Matrix.rank (Matrix.map (q22 (q25.run
        (q83.run i))) fun a => DFunLike.coe a.coeff 1))) (@Transfer.Prog.models_empty q83.stage) (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q104) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast
        (hcard A)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 A) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _
        (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q63 q83)))) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q10 (q15.run (q21.run (q25.run
        (q83.run i))))))) q105 q106 :); have q108 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q100) (Transfer.Prog.rep_read _ _ _ _ _ q101 _ q107) :); have q111 := (fun (q109 : ShelfModel.Sample) =>
        have q110 := (q6 (q7.run (q15.run (q21.run (q25.run (q83.run q109))))) :); (@q0 _ q110 _ _ _ _ _ (q84 q109) :) :); (Transfer.doneBase q83.stage _ (Transfer.finish _ _ q108 q111) :) :);
        (Transfer.dischargeProof _ _ _ h _ q82 q113 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ q4 _ A _ (Rep.reidx q11 q15) q21))) q114 :) :); (Transfer.discharge _ _ q24 _ _ q20 q116 :) :); (Transfer.discharge _ _ (HP S A) _ _ q14 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage
        (Type 1) Type) q118 :) :); (Transfer.discharge _ _ (FintObj S) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ S _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ S q2 q3 q5))) q120 :) :); (Transfer.dischargeProof _ _ _ hs _ (Transfer.tr_nonempty _ _ q3) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q124 :)
      exact Transfer.doneClose _ _ q126); rename_i qc1 qc0; clear S A x qc1 qc0 rank_inflate hs M h; intro S hs capture A x M capture h)
  have : Nonempty A := hs.map x.get
  have ha := Nat.card_pos (α := A)
  have hs := Nat.card_pos (α := S)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast h

variable {x}

lemma Pure.commute_inflate [HIdx B] {M : Op A K G} (hM : M.Pure)
    {y : HP S B} (h : hpOrth x y) (N : Op B K G) :
    Commute (inflate x M) (inflate y N) := by
  show _ * _ = _ * _
  have fa : HFinite A := inferInstance
  have fb : HFinite B := inferInstance
  (suffices q0 : ∀ {A : Type} {M : Matrix A A (MonoidAlgebra K G)}, (∀ (i j : A) (g : G), DFunLike.coe (β := fun (x : G) => K) (M i j).coeff g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem
     (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) → ∀ {S B : Type} {x : Port S A} {y : Port S B}, Port.Orth x y → Finite A → Finite B → ∀ (capture : Fintype S) (N : Matrix B B
     (MonoidAlgebra K G)), Port.infM x M * Port.infM y N = Port.infM y N * Port.infM x M from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 _ _
      let q4 := GermKit.U.standard Type
      let q11 := opObj A K G
      let q60 := opObj B K G
      let q61 := inflate x M
      have q62 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 q61 (inflate y N)
      let q91 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty S
      have q99 := fun (q68 : ShelfModel.Stage) => have q97 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q68 S q69) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q69 (@Transfer.Prog.models_empty q68) q70 :);
        have q95 := (fun (q71 : ShelfModel.Sample → Type) (q72 : Rep q68 A q71) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q71 q73 q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Port ρ.1.2 ρ.2) _ _ q74 :); have q94 := (fun (q76 : Reidx q68) (q77 : (i : ShelfModel.Sample) → Port (q69 (q76.run i)) (q71 (q76.run i))) (q78 : Rep q76.stage x q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ A _ (fun i => q71 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q72 q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q71 (q76.run i)) q79 (Rep.reidx q72 q76) :);
        have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q80 :); have q93 := (fun (q82 : Reidx q76.stage) (q83 : (i : ShelfModel.Sample) → Matrix (q71 (q76.run (q82.run i))) (q71 (q76.run
        (q82.run i))) (MonoidAlgebra K G)) (q84 : Rep q82.stage M q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q69 (q76.run (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx
        (Rep.reidx q70 q76) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q71 (q76.run (q82.run i))) q85 (Rep.reidx (Rep.reidx q72 q76) q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q77 (q82.run i)) q86 (@Rep.reidx _ _ _ x q77 q78 q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q11 _ M _ q83 q87 q84 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q69 (q76.run (q82.run i))) q85 (Rep.reidx (Rep.reidx q70 q76) q82) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2
        (MonoidAlgebra K G)) _ _ q89 :); have q92 := (@Transfer.Prog.fits q82.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2
        (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q11 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q91 A) x) M) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q69 (q76.run (q82.run i))⟩, q71 (q76.run
        (q82.run i))⟩, q77 (q82.run i)⟩, q83 i⟩) q88 q90 :); (Transfer.doneBase q82.stage _ q92 :) :); (Transfer.discharge _ _ q11 _ _ q81 q93 :) :); (Transfer.discharge _ _ (HP S A) _ _ q75 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 (Type 1) Type) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) Type) q97 :)
      let q108 := HMatrix S S (MonoidAlgebra K G)
      let q109 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj S) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q91 S) S) idxFin
      have q141 := fun (q111 : ShelfModel.Stage) => have q139 := (fun (q112 : ShelfModel.Sample → Type) (q113 : Rep q111 S q112) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q112
        (@Transfer.Prog.models_empty q111) q113 :); have q137 := (fun (q114 : ShelfModel.Sample → Type) (q115 : Rep q111 B q114) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ q114 q116 q115 :);
        have q118 := (@Transfer.Prog.rep_readType q111 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q91 B) (fun i => ⟨⟨PUnit.unit, q112 i⟩, q114 i⟩) q117 :);
        have q136 := (fun (q119 : Reidx q111) (q120 : (i : ShelfModel.Sample) → Port (q112 (q119.run i)) (q114 (q119.run i))) (q121 : Rep q119.stage y q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q114 (q119.run i)) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx q115 q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q114 (q119.run i)) q122 (Rep.reidx q115 q119) :);
        have q124 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q123 :); have q135 := (fun (q125 : Reidx q119.stage) (q126 : (i : ShelfModel.Sample) → Matrix (q114 (q119.run (q125.run i))) (q114
        (q119.run (q125.run i))) (MonoidAlgebra K G)) (q127 : Rep q125.stage N q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q112 (q119.run (q125.run i))) (@Transfer.Prog.models_empty q125.stage)
        (Rep.reidx (Rep.reidx q113 q119) q125) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q114 (q119.run (q125.run i))) q128 (Rep.reidx (Rep.reidx q115 q119) q125) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S B) _ y _ (fun i => q120 (q125.run i)) q129 (@Rep.reidx _ _ _ y q120 q121 q125) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2
        (MonoidAlgebra K G)) q60 _ N _ q126 q130 q127 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q112 (q119.run (q125.run i))) q128 (Rep.reidx (Rep.reidx q113 q119) q125) :);
        have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q132 :); have q134 := (@Transfer.Prog.fits q125.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) × Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.1.2 (MonoidAlgebra K G)) (fun ρ => Port.infM ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q60 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP S B) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 q91 B) y) N) (opObj S K G) (fun i => ⟨⟨⟨⟨PUnit.unit, q112 (q119.run (q125.run i))⟩, q114 (q119.run (q125.run i))⟩, q120 (q125.run i)⟩, q126 i⟩) q131 q133 :);
        (Transfer.doneBase q125.stage _ q134 :) :); (Transfer.discharge _ _ q60 _ _ q124 q135 :) :); (Transfer.discharge _ _ (HP S B) _ _ q118 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 (Type 1) Type) q137 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 (Type 1) Type) q139 :)
      have q148 := @HMatrix.mul._proof_1 S S S (MonoidAlgebra K G) MonoidAlgebra.ring.toSemiring qi3 (inflate y N) q61
      have q172 := fun (q1 : ShelfModel.Stage) => have q170 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ q2 q5 q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q6 :); have q169 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Matrix (q2 (q8.run i)) (q2 (q8.run i)) (MonoidAlgebra K G)) (q10 : Rep q8.stage M q9) => have q12 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × Matrix ρ.2 ρ.2
        (MonoidAlgebra K G)) => ∀ (i j : ρ.1.2) (g : G), DFunLike.coe (F := G →₀ K) (β := fun (x : G) => K) (MonoidAlgebra.coeff (ρ.2 i j)) g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) _ _
        (@Transfer.Prog.models_push _ _ _ q11 _ M _ q9 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ A q2 q3 q8)) q10) :); have q168 := (fun (q13 : Reidx q8.stage)
        (q14 : ∀ (i : ShelfModel.Sample) (i_1 j : q2 (q8.run (q13.run i))) (g : G), DFunLike.coe (β := fun (x : G) => K) (q9 (q13.run i) i_1 j).coeff g ≠ OfNat.ofNat (nat_lit 0) → Membership.mem (γ := Set G) {OfNat.ofNat (nat_lit 1)} g) =>
        have q166 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q13.stage S q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ q15 (@Transfer.Prog.models_empty q13.stage) q16 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q13.run i))) q19 (Rep.reidx (Rep.reidx q3 q8) q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q20 :);
        have q164 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q13.stage B q17) => have q163 := (fun (q22 : Reidx q13.stage) (q23 : (i : ShelfModel.Sample) → Port (q15 (q22.run i)) (q2 (q8.run (q13.run (q22.run i)))))
        (q24 : Rep q22.stage x q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run i)) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q16 q22) :); have q26 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ B _ (fun i => q17 (q22.run i)) q25 (Rep.reidx q18 q22) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q26 :); have q162 := (fun (q28 : Reidx q22.stage)
        (q29 : (i : ShelfModel.Sample) → Port (q15 (q22.run (q28.run i))) (q17 (q22.run (q28.run i)))) (q30 : Rep q28.stage y q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run (q28.run i)))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q16 q22) q28) :); have q32 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q13) q22) q28 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _
        (fun i => q2 (q8.run (q13.run (q22.run (q28.run i))))) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q17 (q22.run (q28.run i))) q33 (Rep.reidx (Rep.reidx q18 q22) q28) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP S A) _ x _ (fun i => q23 (q28.run i)) q34 (@Rep.reidx _ _ _ x q23 q24 q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.1.2 ρ.1.2)
        (HP S B) _ y _ q29 q35 q30 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Port.Orth ρ.1.2 ρ.2) _ _ q36 :); have q161 := (fun (q38 : Reidx q28.stage) (q39 : ∀ (i : ShelfModel.Sample), Port.Orth (q23 (q28.run (q38.run i)))
        (q29 (q38.run i))) => have q40 := (Transfer.tr_fact (IsHFinite A) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ A _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ A _ q32 q38))) :);
        have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q22) q28) q38 :); have q104 := (Rep.reidx (@Rep.reidx _ q11 _ M _ (@Rep.reidx _ q11 _ M _ (@Rep.reidx _ q11 _ M q9 q10 q13) q22) q28) q38 :); have q160 := (fun (q41 : Reidx q38.stage)
        (q42 : ∀ (i : ShelfModel.Sample), Finite (q2 (q8.run (q13.run (q22.run (q28.run (q38.run (q41.run i)))))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q17 (q22.run (q28.run (q38.run
        (q41.run i))))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q43 q41) :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q44 :); have q158 := (fun (q46 : Reidx q41.stage)
        (q47 : ∀ (i : ShelfModel.Sample), Finite (q17 (q22.run (q28.run (q38.run (q41.run (q46.run i))))))) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run (q28.run (q38.run (q41.run
        (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (Rep.reidx (Rep.reidx q16 q22) q28) q38) q41) q46) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fintype ρ.2) _ _ q48 :); have q102 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q23 q24 q28) q38) q41) q46 :); have q157 := (fun (q50 : Reidx q46.stage) (q51 : (i : ShelfModel.Sample) → Fintype (q15
        (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run i)))))))) (q52 : Rep q50.stage (I := FintObj S) (α := fun (i : ShelfModel.Sample) => Fintype (q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run i)))))))) idxFin q51) =>
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q17 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ B _ (@Rep.reidx _ q4 _ B _
        (Rep.reidx q43 q41) q46) q50) :); have q54 := (Rep.reidx (@Rep.reidx _ q4 _ B _ (Rep.reidx q43 q41) q46) q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i => q17 (q22.run (q28.run (q38.run (q41.run
        (q46.run (q50.run i))))))) q53 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q55 :); have q63 := (Rep.reidx (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _ (@Rep.reidx _ q4 _ S _
        (Rep.reidx (Rep.reidx q16 q22) q28) q38) q41) q46) q50 :); have q100 := (Rep.reidx (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ (@Rep.reidx _ q4 _ A _ q32 q38) q41) q46) q50 :); have q105 := (Rep.reidx (Rep.reidx
        (Rep.reidx q104 q41) q46) q50 :); have q142 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q29 q30 q38) q41) q46) q50 :); have q156 := (fun (q57 : Reidx q50.stage)
        (q58 : (i : ShelfModel.Sample) → Matrix (q17 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) (q17 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) (MonoidAlgebra K G))
        (q59 : Rep q57.stage N q58) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) (@Transfer.Prog.models_empty q57.stage)
        (Rep.reidx q63 q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) q64 (Rep.reidx q63 q57) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ S _ (fun i => q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) q65 (Rep.reidx q63 q57) :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Fintype ρ.1.2) (FintObj S) _ idxFin _ (fun i => q51 (q57.run i)) q66 (@Rep.reidx _ _ _ _ q51 q52 q57) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ A _ (fun i => q2 (q8.run (q13.run (q22.run (q28.run (q38.run
        (q41.run (q46.run (q50.run (q57.run i)))))))))) q64 (Rep.reidx q100 q57) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S A) _ x _ (fun i => q23 (q28.run (q38.run (q41.run (q46.run (q50.run
        (q57.run i))))))) q101 (Rep.reidx (Rep.reidx q102 q50) q57) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q11 _ M _ (fun i => q9 (q13.run (q22.run (q28.run (q38.run (q41.run (q46.run
        (q50.run (q57.run i))))))))) q103 (Rep.reidx q105 q57) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q106 :); have q110 := (@Transfer.Prog.models_push q57.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q108 q109 q61 (fun i => ⟨⟨⟨⟨PUnit.unit, q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run
        (q57.run i)))))))⟩, q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))⟩, q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))⟩, q51 (q57.run i)⟩) (fun i => Port.infM (q23 (q28.run
        (q38.run (q41.run (q46.run (q50.run (q57.run i))))))) (q9 (q13.run (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))))) q67 q107 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ B _ (fun i =>
        q17 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))) q64 (@Rep.reidx _ q4 _ B _ q54 q57) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) (HP S B) _ y _ (fun i => q29 (q38.run (q41.run
        (q46.run (q50.run (q57.run i)))))) q143 (Rep.reidx q142 q57) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra K G)) q60 _ N _ q58 q144 q59 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q141) _ q145 :); have q147 := (@Transfer.Prog.models_push q57.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun ρ =>
        Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q108 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) q108 q109 q61) (inflate y N)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))⟩, q15 (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))⟩, q15 (q22.run (q28.run (q38.run (q41.run (q46.run
        (q50.run (q57.run i)))))))⟩, q51 (q57.run i)⟩, Port.infM (q23 (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i))))))) (q9 (q13.run (q22.run (q28.run (q38.run (q41.run (q46.run (q50.run (q57.run i)))))))))⟩) (fun i =>
        Port.infM (q29 (q38.run (q41.run (q46.run (q50.run (q57.run i)))))) (q58 i)) q110 q146 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ q148 _ (@Transfer.Prog.models_push _ _ _ q108 _ q61 _ _
        (@Transfer.Prog.models_push _ _ _ q108 q109 _ _ _ q67 q146) q107) :); have q150 := (Transfer.tr_eq (opObj S K G) _ (q61 * inflate y N) (inflate y N * q61) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q147) q149 :); have q154 := (fun
        (q151 : ShelfModel.Sample) => let q152 := (q46.run (q50.run (q57.run q151)) :); (q0 (q14 (q22.run (q28.run (q38.run (q41.run q152))))) (q39 (q41.run q152)) (q42 q152) (q47 (q50.run (q57.run q151))) (q51 (q57.run q151))
        (q58 q151) :) :); (Transfer.doneBase q57.stage _ (Transfer.finish _ _ q150 q154) :) :); (Transfer.discharge _ _ q60 _ _ q56 q156 :) :); (Transfer.discharge _ _ (FintObj S) _ _ q49 q157 :) :); (Transfer.dischargeProof _ _ _ fb _
        (Transfer.tr_fact (IsHFinite B) _ q45) q158 :) :); (Transfer.dischargeProof _ _ _ fa _ q40 q160 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q161 :) :); (Transfer.discharge _ _ (HP S B) _ _ q27 q162 :) :); (Transfer.discharge _ _
        (HP S A) _ _ q21 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q166 :) :);
        (Transfer.dischargeProof _ _ _ hM _ q12 q168 :) :); (Transfer.discharge _ _ q11 _ _ q7 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q170 :)
      exact Transfer.doneClose _ _ q172); rename_i qc2 qc1 qc0; clear S A B x qc2 qc1 commute_inflate qc0 M hM y h N fa fb; intro A M hM S B x y h fa fb capture N)
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  classical
  have he (i j) : M i j = MonoidAlgebra.single 1 ((M i j).coeff 1) := by
    ext g
    by_cases hg : g = 1
    · simp [hg]
    have hz : (M i j).coeff g = 0 := of_not_not fun h' => hg (hM i j g h')
    simp [hg, hz]
  refine h.slide _ _ _ _ ?_
  intro s a b
  rw [he]
  exact MonoidAlgebra.single_one_comm ..

end OAI.NumberTheory.ShaFiniteness.Op
