-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Engine.Capacity
public import OAI.NumberTheory.EllipticRank.Engine.Localize

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

namespace Alphabet

variable {s : Alphabet}

def Owner.tick (j : s.Owner) (d : ℝ) : s.Owner :=
  { j with time := d + j.time }

def tick (d : ℝ) : s.Socket :=
  ⟨fun x => ⟨x.owner.tick d,x.localId⟩,by
    rintro ⟨⟨⟩,_⟩ ⟨⟨⟩,_⟩; simp [Owner.tick]⟩

end Alphabet

open Classical

variable {s : AlphabetH} (d e : ℝˢ)

def Owner.tick (j : Owner s) (d : ℝˢ) : Owner s := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) × ℝ) (fun ρ => Alphabet.Owner (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Alphabet.Owner.tick
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner (delta% ρ.2))
  (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) d) (owners s) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q16 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i))) (q6 : Rep q4.stage j q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
                                                          (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2)
                                                          (owners s) _ j _ q5 q9 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q9 :); have q14 := (fun (q7 : ShelfModel.Sample → ℝ)
                                                          (q8 : Rep q4.stage d q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q10 q8 :); have q13 := (@Transfer.Prog.fits q4.stage
                                                          ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push
                                                          ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s)
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) d) (owners s) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, q7 i⟩) q11 q12 :);
                                                          (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q14 :) :); (Transfer.discharge _ _ (owners s) _ _
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q18 :)
                                                        exact Transfer.doneClose _ _ q20))
def clk (d : ℝˢ) : Socket s := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.tick (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ)
  (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) (sockets s) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 d q2) => have q10 := (fun (q4 : ShelfModel.Sample → Alphabet) (q5 : Rep q1 s q4) =>
                                      have q6 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                      (fixed ℝ) _ d _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q6 :); have q9 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ =>
                                      Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                      (fixed Alphabet) Transfer.Prog.empty s) d) (sockets s) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q8 :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                      (Type 2) Alphabet) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q12 :)
                                    exact Transfer.doneClose _ _ q14))
def Board.tick (D : Board s) (d : ℝˢ) : Board s :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner (delta% (delta% ρ.1).2))) (fun ρ => Finset (Alphabet.Owner (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j
    (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner (delta% (delta% ρ.1).2))) (HFinset (owners s)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
    ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) D) (HFinset (owners s)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (owners s) _
         (fun i => Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q6 :); have q19 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Finset
         (Alphabet.Owner (q2 (q8.run i)))) (q10 : Rep q8.stage D q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
         (Rep.reidx q3 q8) :); have q17 := (fun (q11 : ShelfModel.Sample → ℝ) (q12 : Rep q8.stage d q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q11 q13 q12 :); have q15 := (Transfer.Prog.models_push _
         (fun ρ => Finset (Alphabet.Owner ρ.1.2)) (HFinset (owners s)) _ D _ q9 q14 q10 :); have q16 := (Transfer.Prog.fits _ (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) _
         (HFinset (owners s)) _ q15 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q13))) :);
         (Transfer.doneBase q8.stage _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℝ) q17 :) :); (Transfer.discharge _ _ (HFinset (owners s)) _ _ q7 q19 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q21 :)
       exact Transfer.doneClose _ _ q23))

/-- Simultaneous shift: owner times and variable times. -/
def hop (d : ℝˢ) : Op s := post (clk d) d

/-- Shift even observation offsets. -/
def Guard.tick (g : Guard s) (d : ℝˢ) : Guard s :=
  g.move (clk d) d

@[simp] theorem Owner.tick_zero (j : Owner s) : j.tick 0 = j := by
  (suffices q0 : ∀ {s : Alphabet} (j : Alphabet.Owner s), Alphabet.Owner.tick j 0 = j from (by
      set_option backward.isDefEq.respectTransparency false in
      have q26 := fun (q7 : ShelfModel.Stage) => have q24 := (fun (q8 : ShelfModel.Sample → Alphabet) (q9 : Rep q7 s q8) => have q22 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Alphabet.Owner (q8 (q10.run i)))
        (q12 : Rep q10.stage j q11) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q8 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q11 q15 q12 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q15 :); have q20 := (fun
        (q13 : ShelfModel.Sample → ℝ) (q14 : @Rep q10.stage (fixed ℝ) (fun i => ℝ) 0 q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ q13 q16 q14 :); have q19 := (@Transfer.Prog.fits q10.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (owners s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) 0) (owners s) (fun i =>
        ⟨⟨⟨PUnit.unit, q8 (q10.run i)⟩, q11 i⟩, q13 i⟩) q17 q18 :); (Transfer.doneBase q10.stage _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q20 :) :); (Transfer.discharge _ _ (owners s) _ _
        (@Transfer.Prog.rep_readType q7 _ _ _ _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ _ _ s _ q8 (@Transfer.Prog.models_empty q7) q9)) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Alphabet) q24 :)
      have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i)))
        (q6 : Rep q4.stage j q5) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) (owners s) _ j _ q5 q27 q6 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q28 (@Transfer.tr_std q4.stage ℝ 0) :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q26) _ q29 :); have q32 := (fun (q31 : ShelfModel.Sample) => @q0 (q2 (q4.run q31)) (q5 q31) :); have q33 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (tick j 0) _ _ _ q30 q6) q32 :); (Transfer.doneBase q4.stage _ q33 :) :); (Transfer.discharge _ _ (owners s) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q36 :)
      exact Transfer.doneClose _ _ q38); clear s tick_zero j; intro s j); simp [Alphabet.Owner.tick]

theorem Owner.tick_tick (j : Owner s) : (j.tick d).tick e = j.tick (e+d) := by
  (suffices q0 : ∀ {s : Alphabet} (j : Alphabet.Owner s) (d e : ℝ), Alphabet.Owner.tick (Alphabet.Owner.tick j d) e = Alphabet.Owner.tick j (e + d) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := owners s
      have q31 := fun (q12 : ShelfModel.Stage) => have q29 := (fun (q13 : ShelfModel.Sample → Alphabet) (q14 : Rep q12 s q13) => have q27 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Alphabet.Owner (q13 (q15.run i)))
        (q17 : Rep q15.stage (tick j d) q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ (tick j d) _ q16 q20 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q20 :); have q25 := (fun
        (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage e q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q18 q21 q19 :); have q24 := (@Transfer.Prog.fits q15.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d)) e) q7 (fun i => ⟨⟨⟨PUnit.unit, q13
        (q15.run i)⟩, q16 i⟩, q18 i⟩) q22 q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q25 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ s _ q13 (@Transfer.Prog.models_empty q12) q14)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Alphabet) q29 :)
      have q52 := fun (q33 : ShelfModel.Stage) => have q50 := (fun (q34 : ShelfModel.Sample → Alphabet) (q35 : Rep q33 s q34) => have q48 := (fun (q36 : Reidx q33) (q37 : (i : ShelfModel.Sample) → Alphabet.Owner (q34 (q36.run i)))
        (q38 : Rep q36.stage j q37) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q34 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q35 q36) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ j _ q37 q41 q38 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q41 :); have q46 := (fun (q39 : ShelfModel.Sample → ℝ)
        (q40 : Rep q36.stage d q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q39 q42 q40 :); have q45 := (@Transfer.Prog.fits q36.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ)
        (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Owner ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) d) q7 (fun i => ⟨⟨⟨PUnit.unit, q34 (q36.run i)⟩, q37 i⟩, q39 i⟩) q43 q44 :);
        (Transfer.doneBase q36.stage _ q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage Type ℝ) q46 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q33 _ _ _ _ (@Transfer.Prog.models_push q33
        (PUnit.{1}) _ _ _ s _ q34 (@Transfer.Prog.models_empty q33) q35)) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 2) Alphabet) q50 :)
      have q78 := fun (q59 : ShelfModel.Stage) => have q76 := (fun (q60 : ShelfModel.Sample → Alphabet) (q61 : Rep q59 s q60) => have q74 := (fun (q62 : Reidx q59) (q63 : (i : ShelfModel.Sample) → Alphabet.Owner (q60 (q62.run i)))
        (q64 : Rep q62.stage j q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q60 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q61 q62) :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ j _ q63 q67 q64 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q67 :); have q72 := (fun (q65 : ShelfModel.Sample → ℝ)
        (q66 : Rep q62.stage (e + d) q65) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (e + d) _ q65 q68 q66 :); have q71 := (@Transfer.Prog.fits q62.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ) (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) j) (e + d)) q7 (fun i => ⟨⟨⟨PUnit.unit, q60
        (q62.run i)⟩, q63 i⟩, q65 i⟩) q69 q70 :); (Transfer.doneBase q62.stage _ q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℝ) q72 :) :); (Transfer.discharge _ _ q7 _ _
        (@Transfer.Prog.rep_readType q59 _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ s _ q60 (@Transfer.Prog.models_empty q59) q61)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Alphabet) q76 :)
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q93 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q4.run i)))
        (q6 : Rep q4.stage j q5) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q7 _ j _ q5 q32 q6 :); have q91 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage d q8) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q8 q53 q9 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _ q54 :); have q56 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q7
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (tick j d) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Alphabet.Owner.tick (q5 i) (q8 i)) q32 q55 :); have q89 := (fun
        (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage e q10) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q10 q56 q11 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q57 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q10 (@Transfer.Prog.models_empty q4.stage) q11 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q8 q79 q9 :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd e d) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (e + d) _ (fun i => q10 i + q8 i) q53 q81 :);
        have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q82 :); have q84 := (Transfer.tr_eq _ _ (tick (tick j d) e) (tick j (e + d)) _ _ q58 q83 :); have q87 := (fun (q85 : ShelfModel.Sample) => @q0 (q2
        (q4.run q85)) (q5 q85) (q8 q85) (q10 q85) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q84 q87) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q91 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3)) q93 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q95 :)
      exact Transfer.doneClose _ _ q97); clear s d e tick_tick j; intro s j d e); simp [Alphabet.Owner.tick,add_assoc]

theorem Owner.tick_inj : Function.Injective (fun j : Owner s => j.tick d) :=
  Function.LeftInverse.injective (g := fun j => j.tick (-d)) (fun j => by simp [Owner.tick_tick])

@[simp] theorem clk_zero : (clk 0 : Socket s) = Socket.id s := by
  (suffices q0 : ∀ {s : Alphabet}, Alphabet.tick 0 = Function.Embedding.refl (Alphabet.Store s) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q17 := fun (q4 : ShelfModel.Stage) => have q15 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : @Rep q4 (fixed ℝ) (fun i => ℝ) 0 q5) => have q13 := (fun (q7 : ShelfModel.Sample → Alphabet) (q8 : Rep q4 s q7) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q7 (@Transfer.Prog.models_empty q4) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ q5 q9 q6 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q9 :); have q12 := (@Transfer.Prog.fits q4 ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) 0) (sockets s) (fun i => ⟨⟨PUnit.unit, q7 i⟩, q5 i⟩) q10 q11 :);
        (Transfer.doneBase q4 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 (Type 2) Alphabet) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4 Type ℝ) q15 :)
      have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q17) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2 (@Transfer.Prog.models_empty q1) q3) (@Transfer.tr_std q1 ℝ _)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ s _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (Socket.id._proof_1 s) _ q19 :); have q21 := (Transfer.tr_eq _ _ (clk 0) (Socket.id s) _ _ q18 q20 :);
        have q23 := (Transfer.finish _ _ q21 (fun (q22 : ShelfModel.Sample) => @q0 (q2 q22)) :); (Transfer.doneBase q1 _ q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q24 :)
      exact Transfer.doneClose _ _ q26); clear s clk_zero; intro s); ext x; simp [Alphabet.tick,Alphabet.Owner.tick]

theorem clk_clk : (clk e : Socket s).comp (clk d) = clk (e+d) := by
  (suffices q0 : ∀ {s : Alphabet} (d e : ℝ), Eq (α := Alphabet.Socket s) (Function.Embedding.trans (Alphabet.tick d) (Alphabet.tick e)) (Alphabet.tick (e + d)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q9 : ShelfModel.Stage) => have q20 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q9 d q10) => have q18 := (fun (q12 : ShelfModel.Sample → Alphabet) (q13 : Rep q9 s q12) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ q12 (@Transfer.Prog.models_empty q9) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q10 q14 q11 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Alphabet.Socket ρ.2) _ _ q14 :); have q17 := (@Transfer.Prog.fits q9 ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) (sockets s) (fun i => ⟨⟨PUnit.unit, q12 i⟩, q10 i⟩) q15 q16 :); (Transfer.doneBase q9 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Alphabet) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q20 :)
      have q38 := fun (q25 : ShelfModel.Stage) => have q36 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q25 e q26) => have q34 := (fun (q28 : ShelfModel.Sample → Alphabet) (q29 : Rep q25 s q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q28 (@Transfer.Prog.models_empty q25) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q26 q30 q27 :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q30 :); have q33 := (@Transfer.Prog.fits q25 ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) e) (sockets s) (fun i => ⟨⟨PUnit.unit, q28 i⟩, q26 i⟩) q31 q32 :);
        (Transfer.doneBase q25 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Alphabet) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q36 :)
      have q55 := fun (q42 : ShelfModel.Stage) => have q53 := (fun (q43 : ShelfModel.Sample → ℝ) (q44 : Rep q42 (e + d) q43) => have q51 := (fun (q45 : ShelfModel.Sample → Alphabet) (q46 : Rep q42 s q45) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q45 (@Transfer.Prog.models_empty q42) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (e + d) _ q43 q47 q44 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Socket ρ.2) _ _ q47 :); have q50 := (@Transfer.Prog.fits q42 ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ => Alphabet.tick ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (e + d)) (sockets s) (fun i =>
        ⟨⟨PUnit.unit, q45 i⟩, q43 i⟩) q48 q49 :); (Transfer.doneBase q42 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Alphabet) q51 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℝ) q53 :)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q67 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _
        (@Transfer.Prog.models_push q1 _ _ _ _ d _ q4 q8 q5) :); have q24 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) (clk d) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => Alphabet.tick (q4 i)) q8 q23 :); have q65 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 e q6) =>
        have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ (@Transfer.Prog.models_push q1 _ _ _ _ e _ q6 q8 q7) :); have q40 := (@Transfer.Prog.models_push q1
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (sockets s) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets s)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (clk d)) (clk e) (fun i => ⟨⟨PUnit.unit, q2 i⟩, Alphabet.tick (q4 i)⟩) (fun i => Alphabet.tick (q6 i)) q24 q39 :);
        have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.comp._proof_1 s (clk e) (clk d)) _ q40 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q6 (@Transfer.Prog.models_empty q1) q7 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q4 q56 q5 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd e d) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (e + d) _ (fun i => q6 i + q4 i) q8 q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q55) _ q59 :); have q61 := (Transfer.tr_eq _ _ (Socket.comp (clk e) (clk d)) (clk
        (e + d)) _ _ q41 q60 :); have q63 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 q62) (q4 q62) (q6 q62) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q69 :)
      exact Transfer.doneClose _ _ q71); clear s d e clk_clk; intro s d e); ext x; simp [Alphabet.tick,Alphabet.Owner.tick,add_assoc]

@[simp] theorem hop_zero : (hop 0 : Op s) = 1 := by simp [hop]

theorem hop_hop : (hop e : Op s) * hop d = hop (e+d) := by
  simp [hop,Op.post_mul_post,clk_clk]

namespace Guard

variable (g h : Guard s)

@[simp] theorem tick_zero : g.tick 0 = g := by simp [tick,Guard.move]

theorem tick_tick : (g.tick d).tick e = g.tick (e+d) := by
  simp [tick,move_move,clk_clk]

@[simp] theorem sup_tick : (g ⊔ h).tick d = g.tick d ⊔ h.tick d := by simp [tick,move]

@[simp] theorem tick_see {a : Target s} (r : Sensor a) (t x) :
    ({see r t x} : Guard s).tick d = {see r (t+d) (hop d ⋆ₑ x)} := by
  simp [tick,move,hop]

end Guard

namespace Board
variable (D E : Board s)

theorem mem_tick {j} : j ∈ D.tick d ↔ ∃ i ∈ D, Owner.tick i d = j := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (D : Finset (Alphabet.Owner s)) {j : Alphabet.Owner s}, j ∈ Finset.image (fun j => Alphabet.Owner.tick j d) D ↔ ∃ i ∈ D, Alphabet.Owner.tick i d = j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := owners s
      let q14 := HFinset q6
      have q44 := fun (q21 : ShelfModel.Stage) => have q42 := (fun (q22 : ShelfModel.Sample → Alphabet) (q23 : Rep q21 s q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
        Alphabet.Owner (q22 i)) (@Transfer.Prog.models_empty q21) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q26 :); have q41 := (fun (q28 : Reidx q21) (q29 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q22 (q28.run i)))) (q30 : Rep q28.stage D q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q22 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q23 q28) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i => Alphabet.Owner (q22 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q36 :); have q39 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q28.stage d q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q31 q33 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 _ D _ q29 q34 q30 :); have q38 := (@Transfer.Prog.fits q28.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) D) q14 (fun i => ⟨⟨⟨PUnit.unit, q22 (q28.run i)⟩, q31 i⟩, q29 i⟩) q35 q37 :); (Transfer.doneBase q28.stage _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℝ) q39 :) :); (Transfer.discharge _ _ q14 _ _ q27 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Alphabet) q42 :)
      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
        Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q93 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q92 := (fun
        (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q11.run i)))) (q13 : Rep q11.stage D q12) => have q90 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q11.run
        (q15.run i)))) (q17 : Rep q15.stage j q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx q3 q11) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i => Alphabet.Owner
        (q2 (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q19 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q11.run (q15.run i))) q18 (Rep.reidx (Rep.reidx q5 q11) q15) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 _ D _ (fun i => q12 (q15.run i)) q45 (Rep.reidx q13 q15) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q46 :);
        have q48 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q6) (tick D d) (fun i =>
        ⟨PUnit.unit, Alphabet.Owner (q2 (q11.run (q15.run i)))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q4 (q11.run (q15.run i)))) (q12 (q15.run i))) q20 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) q6 _ j _ q16 q48 q17 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q49 :); have q84 := (fun (q51 : Obj.El q6) (q52 : Reidx q15.stage) (q53 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q11.run
        (q15.run (q52.run i))))) (q54 : Rep q52.stage q51 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i => Alphabet.Owner (q2 (q11.run (q15.run (q52.run i)))))
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx
        (Rep.reidx q3 q11) q15) q52))) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ D _ (fun i => q12 (q15.run (q52.run i))) q55 (@Rep.reidx _ q14 _ D _ (Rep.reidx q13 q15) q52) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q6 _ q51 _ q53 q56 q54 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q57 :); have q78 := (fun (q59 : ShelfModel.Stage) => have q76 := (fun
        (q60 : ShelfModel.Sample → Alphabet) (q61 : Rep q59 s q60) => have q74 := (fun (q62 : Reidx q59) (q63 : (i : ShelfModel.Sample) → Alphabet.Owner (q60 (q62.run i))) (q64 : Rep q62.stage q51 q63) =>
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q60 (q62.run i)) (@Transfer.Prog.models_empty q62.stage) (Rep.reidx q61 q62) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet.Owner ρ.2) q6 _ q51 _ q63 q67 q64 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q67 :); have q72 := (fun (q65 : ShelfModel.Sample → ℝ) (q66 : Rep q62.stage d q65) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q65 q68 q66 :); have q71 := (@Transfer.Prog.fits q62.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ) (fun ρ => Alphabet.Owner ρ.1.1.2)
        (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) q51) d) q6 (fun i => ⟨⟨⟨PUnit.unit, q60 (q62.run i)⟩, q63 i⟩, q65 i⟩) q69 q70 :); (Transfer.doneBase q62.stage _ q71 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℝ) q72 :) :); (Transfer.discharge _ _ q6 _ _ (@Transfer.Prog.rep_readType q59 _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ s _ q60
        (@Transfer.Prog.models_empty q59) q61)) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Alphabet) q76 :) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i =>
        q2 (q11.run (q15.run (q52.run i)))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q15) q52) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q6 _ q51 _ q53 q79 q54 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q11.run (q15.run (q52.run i)))) q80 (Rep.reidx (Rep.reidx (Rep.reidx q5 q11) q15) q52) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q78) _ q81 :); have q83 := (Transfer.tr_eq _ _ (Owner.tick q51 d) _ _ _ q82 (Rep.reidx q17 q52) :); (Transfer.tr_and _ _ _ _ q58 q83 :) :); have q85 := (Transfer.tr_ex q6 _ (fun i =>
        i ∈ D ∧ Owner.tick i d = j) (fun i i_1 => i_1 ∈ q12 (q15.run i) ∧ Alphabet.Owner.tick i_1 (q4 (q11.run (q15.run i))) = q16 i) q19 q84 :); have q88 := (fun (q86 : ShelfModel.Sample) => @q0 (q2 (q11.run (q15.run q86))) (q4 (q11.run
        (q15.run q86))) (q12 (q15.run q86)) (q16 q86) :); have q89 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q50 q85) q88 :); (Transfer.doneBase q15.stage _ q89 :) :); (Transfer.discharge _ _ q6 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ s q2 q3 q11))) q90 :) :); (Transfer.discharge _ _ q14 _ _ q10 q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q95 :)
      exact Transfer.doneClose _ _ q97); clear s d D mem_tick j; intro s d D j); exact Finset.mem_image

@[simp] theorem tick_zero : D.tick 0 = D := by
  apply HFinset.ext; intro; simp [mem_tick]

theorem tick_tick : (D.tick d).tick e = D.tick (e+d) := by
  (suffices q0 : ∀ {s : Alphabet} (e d : ℝ) (D : Finset (Alphabet.Owner s)), Finset.image (fun j => Alphabet.Owner.tick j e) (Finset.image (fun j => Alphabet.Owner.tick j d) D) = Finset.image (fun j => Alphabet.Owner.tick j (e + d)) D from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q8 := owners s
      let q16 := HFinset q8
      have q40 := fun (q17 : ShelfModel.Stage) => have q38 := (fun (q18 : ShelfModel.Sample → Alphabet) (q19 : Rep q17 s q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q18
        (@Transfer.Prog.models_empty q17) q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
        Alphabet.Owner (q18 i)) (@Transfer.Prog.models_empty q17) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q22 :); have q37 := (fun (q24 : Reidx q17) (q25 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q18 (q24.run i)))) (q26 : Rep q24.stage (tick D d) q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q18 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
        (Rep.reidx q19 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Owner (q18 (q24.run i))) (@Transfer.Prog.models_empty q24.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q29) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q32 :); have q35 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24.stage e q27) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ q27 q29 q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 _ (tick D d) _ q25 q30 q26 :);
        have q34 := (@Transfer.Prog.fits q24.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) e) (tick D d)) q16 (fun i => ⟨⟨⟨PUnit.unit, q18 (q24.run i)⟩, q27 i⟩, q25 i⟩) q31 q33 :); (Transfer.doneBase q24.stage _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage Type ℝ) q35 :) :); (Transfer.discharge _ _ q16 _ _ q23 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Alphabet) q38 :)
      have q64 := fun (q41 : ShelfModel.Stage) => have q62 := (fun (q42 : ShelfModel.Sample → Alphabet) (q43 : Rep q41 s q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q42
        (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
        Alphabet.Owner (q42 i)) (@Transfer.Prog.models_empty q41) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q46 :); have q61 := (fun (q48 : Reidx q41) (q49 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q42 (q48.run i)))) (q50 : Rep q48.stage D q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q42 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q43 q48) :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Owner (q42 (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q53) :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q56 :); have q59 := (fun (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q48.stage d q51) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q51 q53 q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 _ D _ q49 q54 q50 :); have q58 := (@Transfer.Prog.fits q48.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) D) q16 (fun i => ⟨⟨⟨PUnit.unit, q42 (q48.run i)⟩, q51 i⟩, q49 i⟩) q55 q57 :); (Transfer.doneBase q48.stage _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q48.stage Type ℝ) q59 :) :); (Transfer.discharge _ _ q16 _ _ q47 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Alphabet) q62 :)
      have q95 := fun (q72 : ShelfModel.Stage) => have q93 := (fun (q73 : ShelfModel.Sample → Alphabet) (q74 : Rep q72 s q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q73
        (@Transfer.Prog.models_empty q72) q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
        Alphabet.Owner (q73 i)) (@Transfer.Prog.models_empty q72) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q77 :); have q92 := (fun (q79 : Reidx q72) (q80 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q73 (q79.run i)))) (q81 : Rep q79.stage D q80) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q73 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q74 q79) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i => Alphabet.Owner (q73 (q79.run i))) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q87 :); have q90 := (fun (q82 : ShelfModel.Sample → ℝ) (q83 : Rep q79.stage (e + d) q82) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
        (e + d) _ q82 q84 q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 _ D _ q80 q85 q81 :); have q89 := (@Transfer.Prog.fits q79.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset
        (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Owner ρ.1.2)) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) (e + d)) D) q16 (fun i =>
        ⟨⟨⟨PUnit.unit, q73 (q79.run i)⟩, q82 i⟩, q80 i⟩) q86 q88 :); (Transfer.doneBase q79.stage _ q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage Type ℝ) q90 :) :); (Transfer.discharge _ _ q16 _ _ q78 q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 (Type 2) Alphabet) q93 :)
      have q114 := fun (q1 : ShelfModel.Stage) => have q112 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q8 _ (fun i =>
        Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q110 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 e q4) => have q108 := (fun
        (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 d q6) => have q107 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q13.run i)))) (q15 : Rep q13.stage D q14) => have q65 := (Transfer.Prog.models_push _
        (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q6 (q13.run i)) q65
        (Rep.reidx q7 q13) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 _ D _ q14 q66 q15 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ (fun i => q4 (q13.run i)) q65 (Rep.reidx q5 q13) :); have q70 := (@Transfer.Prog.models_push q13.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset
        (Alphabet.Owner ρ.1.2)) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) e) (tick D d) (fun i => ⟨⟨PUnit.unit, q2
        (q13.run i)⟩, q4 (q13.run i)⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q6 (q13.run i))) (q14 i)) q69 q68 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q70 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ e _ (fun i => q4 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q5 q13) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
        (fun i => q6 (q13.run i)) q96 (Rep.reidx q7 q13) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd e d) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (e + d) _
        (fun i => q4 (q13.run i) + q6 (q13.run i)) q65 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q16 _ D _ q14 q99 q15 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q95) _ q100 :); have q102 := (Transfer.tr_eq _ _ (tick (tick D d) e) (tick D (e + d)) _ _ q71 q101 :); have q105 := (fun (q103 : ShelfModel.Sample) => @q0 (q2 (q13.run q103)) (q4 (q13.run q103)) (q6
        (q13.run q103)) (q14 q103) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q102 q105) :) :); (Transfer.discharge _ _ q16 _ _ q12 q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q112 :)
      exact Transfer.doneClose _ _ q114); clear s d e D tick_tick; intro s e d D); rw [Finset.image_image]
  exact Finset.image_congr fun i _ => by simp [Alphabet.Owner.tick,add_assoc]

@[simp] theorem sup_tick : (D ⊔ E).tick d = D.tick d ⊔ E.tick d := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (D E : Finset (Alphabet.Owner s)), Finset.image (fun j => Alphabet.Owner.tick j d) (D ∪ E) = Finset.image (fun j => Alphabet.Owner.tick j d) D ∪ Finset.image (fun j =>
     Alphabet.Owner.tick j d) E from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard (Type 1)
      let q7 := owners s
      let q15 := HFinset q7
      have q44 := fun (q21 : ShelfModel.Stage) => have q42 := (fun (q22 : ShelfModel.Sample → Alphabet) (q23 : Rep q21 s q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q22
        (@Transfer.Prog.models_empty q21) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q22 i))
        (@Transfer.Prog.models_empty q21) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q26 :); have q41 := (fun (q28 : Reidx q21) (q29 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q22 (q28.run i))))
        (q30 : Rep q28.stage (D ⊔ E) q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q22 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q23 q28) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q22 (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :);
        have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q36 :); have q39 := (fun (q31 : ShelfModel.Sample → ℝ) (q32 : Rep q28.stage d q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q31 q33 q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 _ (D ⊔ E) _ q29 q34 q30 :); have q38 := (@Transfer.Prog.fits q28.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) (D ⊔ E)) q15 (fun i => ⟨⟨⟨PUnit.unit, q22 (q28.run i)⟩, q31 i⟩, q29 i⟩) q35 q37 :); (Transfer.doneBase q28.stage _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℝ) q39 :) :); (Transfer.discharge _ _ q15 _ _ q27 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 (Type 2) Alphabet) q42 :)
      have q53 := @HFinset.instUnionEl._proof_1 q7 (tick D d) (tick E d)
      have q77 := fun (q54 : ShelfModel.Stage) => have q75 := (fun (q55 : ShelfModel.Sample → Alphabet) (q56 : Rep q54 s q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q55
        (@Transfer.Prog.models_empty q54) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q55 i))
        (@Transfer.Prog.models_empty q54) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q59 :); have q74 := (fun (q61 : Reidx q54) (q62 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q55 (q61.run i))))
        (q63 : Rep q61.stage D q62) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q55 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q56 q61) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q55 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :);
        have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q69 :); have q72 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : Rep q61.stage d q64) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q64 q66 q65 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 _ D _ q62 q67 q63 :); have q71 := (@Transfer.Prog.fits q61.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) D) q15 (fun i => ⟨⟨⟨PUnit.unit, q55 (q61.run i)⟩, q64 i⟩, q62 i⟩) q68 q70 :); (Transfer.doneBase q61.stage _ q71 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q61.stage Type ℝ) q72 :) :); (Transfer.discharge _ _ q15 _ _ q60 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Alphabet) q75 :)
      have q103 := fun (q80 : ShelfModel.Stage) => have q101 := (fun (q81 : ShelfModel.Sample → Alphabet) (q82 : Rep q80 s q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q81
        (@Transfer.Prog.models_empty q80) q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q81 i))
        (@Transfer.Prog.models_empty q80) q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q85 :); have q100 := (fun (q87 : Reidx q80) (q88 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q81 (q87.run i))))
        (q89 : Rep q87.stage E q88) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q81 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q82 q87) :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q81 (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q92) :);
        have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q95 :); have q98 := (fun (q90 : ShelfModel.Sample → ℝ) (q91 : Rep q87.stage d q90) => have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q90 q92 q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 _ E _ q88 q93 q89 :); have q97 := (@Transfer.Prog.fits q87.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) E) q15 (fun i => ⟨⟨⟨PUnit.unit, q81 (q87.run i)⟩, q90 i⟩, q88 i⟩) q94 q96 :); (Transfer.doneBase q87.stage _ q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q87.stage Type ℝ) q98 :) :); (Transfer.discharge _ _ q15 _ _ q86 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 2) Alphabet) q101 :)
      have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q2 i))
        (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q10 :); have q114 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q113 := (fun (q12 : Reidx q1)
        (q13 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q12.run i)))) (q14 : Rep q12.stage D q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i => Alphabet.Owner (q2 (q12.run i)))
        (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ s q2 q3 q12))) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q16 :); have q112 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q12.run (q18.run i)))))
        (q20 : Rep q18.stage E q19) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q12.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q12) q18) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q12.run (q18.run i))) q45 (Rep.reidx (Rep.reidx q5 q12) q18) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q6 _ q7 _ (fun i =>
        Alphabet.Owner (q2 (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q45) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q15 _ D _ (fun i => q13
        (q18.run i)) q47 (Rep.reidx q14 q18) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.1.2) q15 _ E _ q19 q48 q20 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instUnionEl._proof_1 q7 D E) _ q49 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 _ (D ⊔ E) _ (fun i => q13 (q18.run i) ∪ q19 i) q46 q50 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q51 :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ (@Transfer.Prog.models_push _ _ _ q15 _ D _ _ q46 (Rep.reidx q14 q18)) :); have q79 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type 1)
        (fun ρ => Finset ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q6 Transfer.Prog.empty q7) (tick D d) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q12.run (q18.run i)))⟩) (fun i => Finset.image (fun j =>
        Alphabet.Owner.tick j (q4 (q12.run (q18.run i)))) (q13 (q18.run i))) q47 q78 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q15 _ E _ q19 q46 q20 :);
        have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q104 :); have q106 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (fun ρ => Finset ρ.1.2) q15 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q6 Transfer.Prog.empty q7) (tick D d)) (tick E d) (fun i => ⟨⟨PUnit.unit, Alphabet.Owner (q2 (q12.run (q18.run i)))⟩, Finset.image
        (fun j => Alphabet.Owner.tick j (q4 (q12.run (q18.run i)))) (q13 (q18.run i))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q4 (q12.run (q18.run i)))) (q19 i)) q79 q105 :); have q107 := (Transfer.tr_eq _ _ (tick
        (D ⊔ E) d) _ _ _ q52 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q106) :); have q110 := (fun (q108 : ShelfModel.Sample) => @q0 (q2 (q12.run (q18.run q108))) (q4 (q12.run (q18.run q108))) (q13 (q18.run q108)) (q19 q108) :);
        (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q107 q110) :) :); (Transfer.discharge _ _ q15 _ _ q17 q112 :) :); (Transfer.discharge _ _ q15 _ _ q11 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q116 :)
      exact Transfer.doneClose _ _ q118); clear s d D E sup_tick; intro s d D E); exact Finset.image_union ..

@[simp] theorem only_tick (i : Owner s) : ({i} : Board s).tick d = {i.tick d} := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (i : Alphabet.Owner s), Finset.image (fun j => Alphabet.Owner.tick j d) {i} = {Alphabet.Owner.tick i d} from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := owners s
      let q20 := HFinset q9
      have q34 := fun (q10 : ShelfModel.Stage) => have q32 := (fun (q11 : ShelfModel.Sample → Alphabet) (q12 : Rep q10 s q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q11
        (@Transfer.Prog.models_empty q10) q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i =>
        Alphabet.Owner (q11 i)) (@Transfer.Prog.models_empty q10) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q15 :); have q31 := (fun (q17 : Reidx q10) (q18 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q11 (q17.run i)))) (q19 : Rep q17.stage (I := q20) (α := fun (i : ShelfModel.Sample) => Finset (Alphabet.Owner (q11 (q17.run i)))) {i} q18) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _
        (fun i => q11 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q12 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Owner (q11 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q26 :); have q29 := (fun (q21 : ShelfModel.Sample → ℝ)
        (q22 : Rep q17.stage d q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q21 q23 q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q20 _ ({i}) _ q18 q24 q19 :);
        have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) {i}) q20 (fun i => ⟨⟨⟨PUnit.unit, q11 (q17.run i)⟩, q21 i⟩, q18 i⟩) q25 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q17.stage Type ℝ) q29 :) :); (Transfer.discharge _ _ q20 _ _ q16 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Alphabet) q32 :)
      have q42 := @HFinset.instSingletonEl._proof_1 q9 (Owner.tick i d)
      have q62 := fun (q43 : ShelfModel.Stage) => have q60 := (fun (q44 : ShelfModel.Sample → Alphabet) (q45 : Rep q43 s q44) => have q58 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Alphabet.Owner (q44 (q46.run i)))
        (q48 : Rep q46.stage i q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q44 (q46.run i)) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q9 _ i _ q47 q51 q48 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q51 :); have q56 := (fun (q49 : ShelfModel.Sample → ℝ)
        (q50 : Rep q46.stage d q49) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q49 q52 q50 :); have q55 := (@Transfer.Prog.fits q46.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) × ℝ)
        (fun ρ => Alphabet.Owner ρ.1.1.2) (fun ρ => Alphabet.Owner.tick ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
        Alphabet.Owner ρ.2) q9 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) i) d) q9 (fun i => ⟨⟨⟨PUnit.unit, q44 (q46.run i)⟩, q47 i⟩, q49 i⟩) q53 q54 :);
        (Transfer.doneBase q46.stage _ q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage Type ℝ) q56 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _ (@Transfer.Prog.models_push q43
        (PUnit.{1}) _ _ _ s _ q44 (@Transfer.Prog.models_empty q43) q45)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 2) Alphabet) q60 :)
      have q77 := fun (q1 : ShelfModel.Stage) => have q75 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q73 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q71 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Alphabet.Owner (q2 (q6.run i))) (q8 : Rep q6.stage i q7) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q9 _ (fun i => Alphabet.Owner (q2 (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ s q2 q3 q6))) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.2) q9 _ i _ q7 q35 q8 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q9 i) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q6.run i)) q38
        (Rep.reidx q5 q6) :); have q40 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) d) ({i}) (fun i => ⟨⟨PUnit.unit, q2 (q6.run i)⟩, q4 (q6.run i)⟩) (fun i => {q7 i}) q39 q37 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q34) _ q40 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Owner ρ.2) q9 _ i _ q7 q38 q8 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q6.run i)) q63
        (Rep.reidx q5 q6) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q64 :); have q66 := (@Transfer.Prog.models_push q6.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q9
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q9) (Owner.tick i d) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q6.run i))⟩) (fun i => Alphabet.Owner.tick (q7 i) (q4
        (q6.run i))) q35 q65 :); have q67 := (Transfer.tr_eq _ _ (tick {i} d) _ _ _ q41 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q66) :); have q69 := (fun (q68 : ShelfModel.Sample) => @q0 (q2 (q6.run q68)) (q4 (q6.run q68)) (q7 q68) :);
        (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q67 q69) :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ s _ q2
        (@Transfer.Prog.models_empty q1) q3)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q75 :)
      exact Transfer.doneClose _ _ q77); clear s d only_tick i; intro s d i); exact Finset.image_singleton ..

theorem tick_mono {D E : Board s} (l : D ≤ E) : D.tick d ≤ E.tick d :=
  sup_eq_right.mp (by rw [← sup_tick,sup_eq_right.mpr l])

theorem tick_card : HFinset.card (D.tick d) ≤ HFinset.card D := by
  (suffices q0 : ∀ {s : Alphabet} (d : ℝ) (D : Finset (Alphabet.Owner s)), Finset.card (Finset.image (fun j => Alphabet.Owner.tick j d) D) ≤ Finset.card D from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := owners s
      let q14 := HFinset q6
      have q39 := fun (q16 : ShelfModel.Stage) => have q37 := (fun (q17 : ShelfModel.Sample → Alphabet) (q18 : Rep q16 s q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q17
        (@Transfer.Prog.models_empty q16) q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
        Alphabet.Owner (q17 i)) (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q21 :); have q36 := (fun (q23 : Reidx q16) (q24 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner
        (q17 (q23.run i)))) (q25 : Rep q23.stage D q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q17 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q18 q23) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i => Alphabet.Owner (q17 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :);
        have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q31 :); have q34 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q23.stage d q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ d _ q26 q28 q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 _ D _ q24 q29 q25 :); have q33 := (@Transfer.Prog.fits q23.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × ℝ) × Finset (Alphabet.Owner ρ.1.2)) (fun ρ => Finset (Alphabet.Owner ρ.1.1.2)) (fun ρ => Finset.image (fun j => Alphabet.Owner.tick j ρ.1.2) ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Alphabet) × ℝ) (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty s) d) D) q14 (fun i => ⟨⟨⟨PUnit.unit, q17 (q23.run i)⟩, q26 i⟩, q24 i⟩) q30 q32 :); (Transfer.doneBase q23.stage _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q23.stage Type ℝ) q34 :) :); (Transfer.discharge _ _ q14 _ _ q22 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Alphabet) q37 :)
      have q60 := fun (q1 : ShelfModel.Stage) => have q58 := (fun (q2 : ShelfModel.Sample → Alphabet) (q3 : Rep q1 s q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Owner ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
        Alphabet.Owner (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q9 :); have q56 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 d q4) => have q55 := (fun
        (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Finset (Alphabet.Owner (q2 (q11.run i)))) (q13 : Rep q11.stage D q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q6 _ (fun i =>
        Alphabet.Owner (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q11.stage)
        (@Rep.reidx q1 _ _ s q2 q3 q11))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ s _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q4 (q11.run i)) q40 (Rep.reidx q5 q11) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Owner ρ.1.2)) q14 _ D _ q12 q41 q13 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q42 :); have q44 := (@Transfer.Prog.models_push q11.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q6) (tick D d) (fun i => ⟨PUnit.unit, Alphabet.Owner (q2 (q11.run i))⟩) (fun i => Finset.image (fun j => Alphabet.Owner.tick j (q4 (q11.run i))) (q12 i)) q15 q43 :);
        have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q6 (tick D d)) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (tick D d)) _ (fun i => Finset.card (Finset.image
        (fun j => Alphabet.Owner.tick j (q4 (q11.run i))) (q12 i))) (@Transfer.Prog.models_empty q11.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q14 _ D _ q12 q15 q13 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q6 D) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card D) _ (fun i => Finset.card (q12 i)) q46 q48 :);
        have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q11.run q51)) (q4 (q11.run q51)) (q12 q51) :); (Transfer.doneBase q11.stage _
        (Transfer.finish _ _ q50 q53) :) :); (Transfer.discharge _ _ q14 _ _ q10 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Alphabet) q58 :)
      exact Transfer.doneClose _ _ q60); clear s d D tick_card; intro s d D); exact Finset.card_image_le
