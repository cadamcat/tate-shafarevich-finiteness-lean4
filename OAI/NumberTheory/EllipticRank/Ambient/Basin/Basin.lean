-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

instance : Finite A.Chip := Finite.of_surjective
  (fun c : FinEmb k₀.K p × A.g.Tile => Chip.mk c.1 c.2)
  (fun c => ⟨⟨c.v,c.i⟩,rfl⟩)

instance : Nonempty A.Chip :=
  ⟨⟨Classical.ofNonempty,⟨0,A.g.pos⟩⟩⟩

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma exists_cell (p) : ∃ _ : z.Cell p, True := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) (p : Nat.Primes), let a₀ : Atlas fld p n bar := maps p; let this : IsTotallyComplex fld.K := hl; let this : Finite L := hf; let this : Fintype L := Fintype.ofFinite L;
     let this : Nonempty L := he; ∃ (x : Atlas.Chip (maps p)), True from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q115 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q113 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q111 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q109 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q107 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) =>
        have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q13 :); have q105 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.n q15) => have q103 := (fun (q17 : Reidx q13.stage)
        (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run i)) q19 (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q101 := (fun
        (q22 : Reidx q17.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < q15 (q17.run (q22.run i))) => have q34 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q13) q17) q22 :); have q99 := (fun (q24 : ShelfModel.Sample → ℝ)
        (q25 : Rep q22.stage z.bar q24) => have q97 := (fun (q26 : Reidx q22.stage) (q27 : ∀ (i : ShelfModel.Sample), q24 (q26.run i) = q24 (q26.run i)) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q17) q22) q26 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run i)))))))) (@Transfer.Prog.models_empty q26.stage) q29 :);
        have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q30 :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q17) q22) q26 :); have q95 := (fun (q32 : Reidx q26.stage)
        (q33 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run i))))))))).K) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q11 (q13.run (q17.run (q22.run (q26.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q34 q26) q32) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q35 :);
        have q93 := (fun (q37 : Reidx q32.stage) (q38 : ∀ (i : ShelfModel.Sample), Finite (q11 (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run i)))))))) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q26) q32) q37 :);
        have q91 := (fun (q39 : Reidx q37.stage) (q40 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run i))))))))) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run i))))))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q29 q32) q37) q39) :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q42 q32) q37) q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q26.run
        (q32.run (q37.run (q39.run i))))))) q41 q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q24 (q26.run (q32.run (q37.run (q39.run i))))) q44 (Rep.reidx q45 q39) :);
        have q47 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q46 :); have q90 := (fun (q48 : Reidx q39.stage) (q49 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run i)))))))))))) p (q15 (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run i)))))))) (q24 (q26.run (q32.run (q37.run (q39.run (q48.run i)))))))
        (q50 : Rep q48.stage (maps z) q49) => have q55 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q29 q32) q37) q39) q48 :); have q88 := (fun (q51 : Reidx q48.stage) (q52 : ∀ (i : ShelfModel.Sample), q49
        (q51.run i) = q49 (q51.run i)) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run
        (q48.run (q51.run i))))))))))))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q55 q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q26.run (q32.run (q37.run
        (q39.run (q48.run (q51.run i))))))))) q56 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q43 q48) q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q24 (q26.run (q32.run (q37.run (q39.run
        (q48.run (q51.run i))))))) q57 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q45 q39) q48) q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
        (fun i => q49 (q51.run i)) q58 (@Rep.reidx _ _ _ _ q49 q50 q51) :); have q86 := (fun (q53 : ShelfModel.Sample → Nat.Primes) (q54 : Rep q51.stage p q53) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q53 q59 q54 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q60 :); have q62 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q61 q61 :); have q85 := (fun
        (q63 : Reidx q51.stage) (q64 : ∀ (i : ShelfModel.Sample), q49 (q51.run (q63.run i)) (q53 (q63.run i)) = q49 (q51.run (q63.run i)) (q53 (q63.run i))) => have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run i)))))))))))))) (@Transfer.Prog.models_empty q63.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q55 q51) q63) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q53 (q63.run i)) q65 (Rep.reidx q54 q63) :); have q67 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q43 q48) q51) q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run
        (q63.run i)))))))))) q66 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q24 (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run i)))))))) q68 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q45 q39) q48) q51) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q49 (q51.run
        (q63.run i))) q69 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q49 q50 q51) q63) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q70 :); have q76 := (fun (q72 : Cell z p) (q73 : Reidx q63.stage)
        (q74 : (i : ShelfModel.Sample) → Atlas.Chip (q49 (q51.run (q63.run (q73.run i))) (q53 (q63.run (q73.run i))))) (q75 : Rep q73.stage q72 q74) => @Transfer.tr_const q73.stage True :); have q77 := (Transfer.tr_ex (chip z p) _ (fun x =>
        True) (fun i x => True) q71 q76 :); have q83 : (∀ (q78 : ShelfModel.Sample), let a₀ : Atlas (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78)))))))))))))) (q53
                                                                                       (q63.run q78)) (q15 (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78)))))))))) (q24 (q26.run (q32.run (q37.run
                                                                                       (q39.run (q48.run (q51.run (q63.run q78)))))))) := q49 (q51.run (q63.run q78)) (q53 (q63.run q78));
                                              let this : IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78)))))))))))))).K := q33 (q37.run (q39.run
                                              (q48.run (q51.run (q63.run q78))))); let this : Finite (q11 (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78))))))))))) := q38 (q39.run (q48.run
                                              (q51.run (q63.run q78)))); let this : Fintype (q11 (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78))))))))))) := Fintype.ofFinite (q11 (q13.run
                                              (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78)))))))))));
                                              let this : Nonempty (q11 (q13.run (q17.run (q22.run (q26.run (q32.run (q37.run (q39.run (q48.run (q51.run (q63.run q78))))))))))) := q40 (q48.run (q51.run (q63.run q78))); ∃ (x : Atlas.Chip (q49
                                              (q51.run (q63.run q78)) (q53 (q63.run q78)))), True) := (fun (q78 : ShelfModel.Sample) => let q79 := (q48.run (q51.run (q63.run q78)) :); let q80 := (q37.run (q39.run q79) :);
        let q81 := (q26.run (q32.run q80) :); (q0 _ (q7 (q9.run (q13.run (q17.run (q22.run q81))))) _ _ (q23 q81) (q24 q81) (q33 q80) (q38 (q39.run q79)) (q40 q79) (q49 (q51.run (q63.run q78))) (q53 (q63.run q78)) :) :);
        (Transfer.doneBase q63.stage _ (Transfer.finish _ _ q77 q83) :) :); (Transfer.dischargeProof _ _ _ rfl _ q62 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51.stage Type Nat.Primes) q86 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q49 q49 q50 q50) q88 :) :); (Transfer.discharge _ _ (atlases z) _ _ q47 q90 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
        (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q34 q26) q32) q37)) q91 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q36) q93 :) :);
        (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q31 q95 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q25 q25) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q22.stage Type ℝ) q99 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q21 q101 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q105 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage
        (Type 1) Type) q109 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q111 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q113 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q115 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q117 :)
      exact Transfer.doneClose _ _ q119); clear p; intro fld kit L n hn bar _ _ _ maps p a₀ _ _ _ _); exact ⟨Classical.ofNonempty,trivial⟩

variable {d : z.Pulse p} {t : z.G.R}

/-- Pulse d plays roll t. -/
def Plays (d : z.Pulse p) (t : z.G.R) :=
  z.Beats d t.val

lemma plays_of_beats {h : ℝˢ} (k : z.Beats d h) (m : z.G.Mod h) :
    z.Plays d (z.G.res h) := fun c => by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          let q2 := z.toSettings
                                          let q3 := Scale.v q2.G
                                          let q4 := Cell.height c (ieval d c)
                                          let q5 := Scale.R.val (Scale.res q2.G h)
                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                          let q9 := Tropic.Step.two q8
                                          let q10 := q4 - q5
                                          let q11 := Tropic.Step.one q8
                                          have q12 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h_1 => h - q5) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                            (fun h => q5) fun h => q4) (Tropic.fork q8 5 (fun h_1 => q4 - h) fun h_1 => h)) }) 5 (q4 - h) 13 rfl rfl
                                          have q13 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h_1 => h - q5) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                            (fun h => q5) fun h => q4) (Tropic.fork q8 5 (fun h_1 => q4 - h) fun h_1 => h)) }) 6 h 13 rfl rfl
                                          have q14 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h_1 => h - q5) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                            (fun h => q5) fun h => q4) (Tropic.fork q8 5 (fun h_1 => q4 - h) fun h_1 => h)) }) 4 q4 13 rfl rfl
                                          have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q8 q4 h)
                                          have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 0 _ 13 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 3 q5 13 rfl rfl) h _ q13 (@Tropic.Op.subRow q8 h q5))
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ q10 _ (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 3 q5 13 rfl rfl) q4 _
                                            (@Tropic.spot_intro q8 _ 4 q4 13 rfl rfl) (@Tropic.Op.subRow q8 q4 q5)) _ q17
                                          have q20 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q11 (q4 - h)) (@Iff.refl _) (k c)
                                          have q23 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q24 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                          have q25 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q2.bar q11 (And.left q23) (Tropic.Step.cmp_z _ _ _ _ q24)
                                          have q29 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h_1 => h - q5) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                            (fun h => q5) fun h => q4) (Tropic.fork q8 5 (fun h_1 => q4 - h) fun h_1 => h)) }) 0 (h - q5) 13 rfl rfl
                                          have q36 := fun (q1 : ¬AlmostEq q3 q4 q5) => have q22 := (fun (q21 : ¬Tropic.Cmp q8 q3 q11 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                            (Classical.byContradiction q22) q25 :); have q28 := (fun (q19 : Tropic.Cmp q8 q9 q10 (q4 - h)) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _
                                            (@Tropic.spot_intro q8 _ 1 q11 13 rfl rfl) q20 (Tropic.Step.cmp_link _ _ _ _ q19 q26) _ (@Tropic.Mag.plus q8 _ q3 _ (@Tropic.Mag.weak q8 _ q3 q3 q11 _
                                            (@Tropic.spot_intro q8 _ 1 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl) (Classical.byContradiction q22) q25 (@Tropic.Mag.rootMark q8 q3)) _ (@Tropic.Mag.weak q8 _ q3 q9 q10 _
                                            (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl) _ _ q12 q19 q26 (@Tropic.Mag.twoMark q8 q3))) (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q33 := (fun
                                            (q6 : ¬Tropic.Cmp q8 q9 q10 (h - q5)) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q28) (Tropic.Pack.spot (Nat.pow 13 0))
                                            (Tropic.Lin.ofSmall _ _ false _ false _ _ q29 q6) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q18) _ q30 :); (Tropic.Lin.finish q8
                                            ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h_1 => h - q5) (Tropic.fork q8 1 (fun h => q11) fun h => q10)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q5) fun h => q4)
                                            (Tropic.fork q8 5 (fun h_1 => q4 - h) fun h_1 => h)) }) false q10 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                            (Tropic.Pack.spot (Nat.pow 13 0)))) q31 0 (@Tropic.checked q8 _ _ 13 rfl rfl) q26 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :);
                                            have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                            (@Scale.res_approx _ h) m)) q34 _ (@Tropic.Mag.plus q8 _ q3 _ (@Tropic.Mag.weak q8 _ q3 q3 q11 _ (@Tropic.spot_intro q8 _ 1 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl)
                                            (Classical.byContradiction q22) q25 (@Tropic.Mag.rootMark q8 q3)) _ (@Tropic.Mag.weak q8 _ q3 q9 q10 _ (@Tropic.spot_intro q8 _ 2 q10 13 rfl rfl) _ _ q29 (Classical.byContradiction q33) q26
                                            (@Tropic.Mag.twoMark q8 q3))) (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :)
                                          exact Classical.byContradiction q36)

variable {z}

lemma Plays.low (h : z.Plays d t) :
    ∃ a, 0 ≤ a ∧ z.G.Mod a ∧ z.G.res a = t ∧
      ∀ c : z.Cell p, a*z.n*c.freq ≤ d c * c.tick := by
  obtain ⟨w,l⟩ : ∃ w : z.Cell p, ∀ c, w.height (d w) ≤ Cell.height c (d c) := by
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {d : Atlas.Chip (capture_3 p) → ℕ}, ∃ w, ∀ (c : Atlas.Chip
       (capture_3 p)), Nat.cast (d w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast capture_1 ≤ Nat.cast (d c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := fixed ℝ
        let q24 := chip z p
        let q54 : (Hy ℝ) := hnatCast z.n
        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q119 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q117 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q115 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q114 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
          (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q20 (Rep.reidx q9 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q15.stage Type ℕ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q113 := (fun (q28 : Reidx q15.stage)
          (q29 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i)))) → ℕ) (q30 : Rep q28.stage d q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
          q2 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q15) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run i))) q31
          (Rep.reidx (Rep.reidx q5 q15) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run i))) q32 (Rep.reidx (Rep.reidx q7 q15) q28) :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run i))) q33 (Rep.reidx (Rep.reidx q9 q15) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
          (fun i => q16 (q28.run i)) q34 (@Rep.reidx _ _ _ _ q16 q17 q28) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q35 :);
          have q106 : (∀ (q37 : Cell z p) (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))), Rep q38.stage q37 q39 → Transfer.Tr q38.stage
            (∀ (x : Obj.El q24), Cell.height q37 (ieval d q37) ≤ Cell.height x (ieval d x)) fun i => ∀ (y : Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))), Nat.cast (q29 (q38.run i) (q39 i)) * (Atlas.Chip.P
            (q39 i)).μ / (Atlas.Chip.cell (q39 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run i)))) ≤ Nat.cast (q29 (q38.run i) y) * (Atlas.Chip.P y).μ / (Atlas.Chip.cell y).b / Nat.cast (q6 (q15.run (q28.run (q38.run i))))) := (fun
          (q37 : Cell z p) (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _
          (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q28.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q28) q38) :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q28) q38) :); have q43 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q28) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run
          (q28.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q28) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q28.run
          (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q28) q38) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q45 :); let q51 := (ieval d q37 :);
          let q52 := (hnatCast q51 * Cell.tick q37 :); let q53 := (q52 / Cell.freq q37 :); have q55 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q53 q54 :); have q56 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q52
          (Cell.freq q37) :); have q57 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q51) (Cell.tick q37) :);
          have q104 : (∀ (q47 : Cell z p) (q48 : Reidx q38.stage) (q49 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (p := q4 (q15.run (q28.run (q38.run (q48.run i))))) (q16 (q28.run (q38.run
            (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))), Rep q48.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (p := q4 (q15.run (q28.run (q38.run
            (q48.run i))))) (q16 (q28.run (q38.run (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) q47 q49 → Transfer.Tr q48.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) =>
            ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q10 (Transfer.Prog.push Unit (fun
            (ρ : Unit) => ℝ) q10 Transfer.Prog.empty (Cell.height q37 q51)) (Cell.height q47 (ieval d q47)))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) =>
            ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * PrismRaw.μ (K := (q2 (q15.run (q28.run (q38.run (q48.run i))))).K)
            (v := Atlas.Chip.v (q39 (q48.run i))) (toPrismRaw (Atlas.Chip.P (q39 (q48.run i)))) / (Atlas.Chip.cell (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run (q38.run
            (q48.run i))))))) (Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))))) : ℝ) (Sigma.snd (β := fun
            (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * PrismRaw.μ (K := (q2 (q15.run (q28.run (q38.run
            (q48.run i))))).K) (v := Atlas.Chip.v (q39 (q48.run i))) (toPrismRaw (Atlas.Chip.P (q39 (q48.run i)))) / (Atlas.Chip.cell (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run
            (q38.run (q48.run i))))))) (Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i))))))) : ℝ)) := (fun (q47 : Cell z p)
          (q48 : Reidx q38.stage) (q49 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) (q50 : Rep q48.stage q47 q49) => have q58 := (Rep.reidx (Rep.reidx
          (Rep.reidx (Rep.reidx q7 q15) q28) q38) q48 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q28) q38) q48 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q28) q38) q48 :);
          have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q28.run (q38.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q60 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run (q38.run (q48.run i))))) q61 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
          (q15.run (q28.run (q38.run (q48.run i))))) q62 q58 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q28) q38) q48 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run
          (q28.run (q38.run (q48.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q28.run (q38.run (q48.run i)))) q65
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q28) q38) q48) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q66 :); have q68 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip (q16 (q28.run (q38.run (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) q67 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q68 (@Transfer.tr_std q48.stage Type ℕ) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q24
          (fixed ℕ)) _ d _ (fun i => q29 (q38.run (q48.run i))) q69 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q29 q30 q38) q48) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ q37 _ (fun i => q39 (q48.run i)) q70
          (@Rep.reidx _ q24 _ q37 q39 q40 q48) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 (fixed ℕ) d q37) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q51 _ (fun i => q29 (q38.run
          (q48.run i)) (q39 (q48.run i))) (@Transfer.Prog.models_empty q48.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q51) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ (hnatCast q51) _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tick._proof_1 qi1 z p q37) _
          (@Transfer.Prog.models_push _ _ _ q24 _ q37 _ _ q66 (@Rep.reidx _ q24 _ q37 q39 q40 q48)) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick q37) _ (fun i => (Atlas.Chip.P (q39 (q48.run i))).μ) q75 q76 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q52 _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q77) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q37) _ (@Transfer.Prog.models_push _ _ _ q24 _ q37 _ _ q66 (@Rep.reidx _ q24 _ q37 q39 q40 q48)) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq q37) _ (fun i => (Atlas.Chip.cell (q39 (q48.run i))).b) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q53 _ (fun i => Nat.cast (q29
          (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ / (Atlas.Chip.cell (q39 (q48.run i))).b) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q80) :);
          have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q48.stage) q58) :);
          have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q54 _ (fun i => Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.height q37 q51) _
          (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ / (Atlas.Chip.cell (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i))))))
          (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q83) :); let q85 := (ieval d q47 :); let q86 := (hnatCast q85 * Cell.tick q47 :); let q87 := (q86 / Cell.freq q47 :);
          have q88 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q87 q54 :); have q89 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q86 (Cell.freq q47) :); have q90 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q85)
          (Cell.tick q47) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 (fixed ℕ) d q47) _ (@Transfer.Prog.models_push _ _ _ q24 _ q47 _ q49 q70 q50) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q85 _ (fun i => q29 (q38.run (q48.run i)) (q49 i)) (@Transfer.Prog.models_empty q48.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q85) _ q92 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast q85) _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q49 i))) (@Transfer.Prog.models_empty q48.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Cell.tick._proof_1 qi1 z p q47) _ (@Transfer.Prog.models_push _ _ _ q24 _ q47 _ q49 q66 q50) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick q47) _ (fun i => (Atlas.Chip.P (q49 i)).μ) q94 q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q86 _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q96) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q47) _ (@Transfer.Prog.models_push _ _ _ q24 _ q47 _ q49 q66 q50) :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq q47) _ (fun i => (Atlas.Chip.cell (q49 i)).b) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q87 _ (fun i => Nat.cast (q29 (q38.run
          (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q99) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ q54 _ (fun i => Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q100 q82 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.height q47 q85) _ (fun i => Nat.cast (q29 (q38.run (q48.run i))
          (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q84 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q101) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q102 :) :); (@Transfer.tr_all q38.stage q24 (fun i => Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))) (fun c => Cell.height q37 q51 ≤ Cell.height c (ieval d c)) (fun i c => Nat.cast
          (q29 (q38.run i) (q39 i)) * (Atlas.Chip.P (q39 i)).μ / (Atlas.Chip.cell (q39 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run i)))) ≤ Nat.cast (q29 (q38.run i) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run
          (q28.run (q38.run i))))) q46 q104 :) :); have q107 := (Transfer.tr_ex q24 _ (fun w => ∀ (c : Cell z p), Cell.height w (ieval d w) ≤ Cell.height c (ieval d c)) (fun i w => ∀ (c : Atlas.Chip (q16 (q28.run i) (q4 (q15.run
          (q28.run i))))), Nat.cast (q29 i w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast (q6 (q15.run (q28.run i))) ≤ Nat.cast (q29 i c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run
          (q28.run i)))) q36 q106 :); have q111 : (∀ (q108 : ShelfModel.Sample), ∃ w, ∀ (c : Atlas.Chip (q16 (q28.run q108) (q4 (q15.run (q28.run q108))))), Nat.cast (q29 q108 w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast (q6
                                        (q15.run (q28.run q108))) ≤ Nat.cast (q29 q108 c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run (q28.run q108)))) := (fun (q108 : ShelfModel.Sample) => let q109 := (q15.run
          (q28.run q108) :); (@q0 (q2 q109) (q4 q109) (q6 q109) (q8 q109) (q16 (q28.run q108)) (q29 q108) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q107 q111) :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q27 q113 :) :);
          (Transfer.discharge _ _ (atlases z) _ _ q14 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q121 :)
        exact Transfer.doneClose _ _ q123); clear p d low h; intro capture p capture capture capture d); exact Finite.exists_min _
  have := h w
  refine ⟨w.height (d w), by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q2 := fun (q1 : ¬0 ≤ Cell.height w (ieval d w)) => q1 (@Cell.height_nonneg qi1 z p w (ieval d w))
                              exact Classical.byContradiction q2), by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1
                                                                       let q2 := z.toSettings
                                                                       let q3 := Cell.height w (ieval d w)
                                                                       have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                       let q7 := Tropic.Step.one q6
                                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                       let q12 := Scale.v q2.G
                                                                       have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t)
                                                                         fun h => Scale.R.val t) }) 3 (Scale.R.val t) 7 rfl rfl
                                                                       have q15 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t)
                                                                         fun h => Scale.R.val t) }) 0 q7 7 rfl rfl
                                                                       have q20 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t)
                                                                         fun h => Scale.R.val t) }) 2 (q3 - Scale.R.val t) 7 rfl rfl
                                                                       have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q7 (q3 - Scale.R.val t)) (@Iff.refl _) this
                                                                       have q33 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t)
                                                                         fun h => Scale.R.val t) }) 1 q3 7 rfl rfl
                                                                       have q34 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t) fun h =>
                                                                         Scale.R.val t) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                       have q36 := fun (q1 : ¬Scale.Mod q2.G q3) => have q19 := (fun (q11 : Tropic.Promo q6 true q3 (Scale.R.val t)) => have q13 := (Tropic.Step.cmp_link _
                                                                         (Tropic.Step.two q6) _ _ (Tropic.Step.promo_cmp _ _ _ _ q11) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15
                                                                         (@Scale.R.mod q2.G t) q13 (Tropic.Mag.rootMark q6 q12) :); have q17 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q14
                                                                         (Tropic.Step.promo_cmp _ _ _ _ q11) (Tropic.Step.cmp_z q6 q12 q3 q7 q1) (Tropic.Mag.twoMark q6 q12) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17)
                                                                         (@Tropic.checked q6 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q25 := (fun (q23 : Tropic.Good q6 true true q3) =>
                                                                         have q24 := (Tropic.Step.sign_zero q6 q3 (@Cell.height_nonneg qi1 z p w (ieval d w)) q23 :); (Tropic.Step.cmp_z q6 q12 q3 q7 q1 q24 :) :); have q27 := (fun
                                                                         (q10 : ¬Tropic.Promo q6 true q3 (q3 - Scale.R.val t)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q10) :);
                                                                         have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 7 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q6 _ 3 _ 7 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q21 :); (Tropic.Lin.finish q6
                                                                         ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q3) (Tropic.fork q6 2 (fun h => q3 - Scale.R.val t) fun h =>
                                                                         Scale.R.val t) }) true q3 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q22 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q25 :) :);
                                                                         have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ (Tropic.Step.two q6) _ _ q28
                                                                         (Tropic.Step.cmp_z q6 q12 q3 q7 q1) :); have q31 := (Tropic.Mag.strong _ _ q12 _ _ _ q20 _ _ q15 q30 q29 :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
                                                                         (@Tropic.Mag.weak q6 _ q12 _ q3 _ (@Tropic.spot_intro q6 _ 1 q3 7 rfl rfl) _ _ q20 q28 (Tropic.Step.cmp_z q6 q12 q3 q7 q1) (Tropic.Mag.twoMark q6 q12)) :);
                                                                         have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q33 q1 q9 _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :)
                                                                       exact Classical.byContradiction q36), by 
                                                                      (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1
                                                                       let q2 := z.toSettings
                                                                       let q3 := Cell.height w (ieval d w)
                                                                       let q4 := Scale.res q2.G q3
                                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                       let q8 := Scale.v q2.G
                                                                       let q9 := Tropic.Step.one q7
                                                                       have q12 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q13 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q14 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q9 (And.left q12) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                       let q15 := Tropic.Step.two q7
                                                                       let q17 := Scale.R.val q4
                                                                       let q18 := q3 - q17
                                                                       let q19 := Tropic.Op.sub q7 q17 (Scale.R.val t)
                                                                       let q20 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q18) (Tropic.fork q7 1 (fun h => q9) fun h => q19)) (Tropic.fork q7 4
                                                                         (Tropic.fork q7 3 (fun h => q3) fun h => Scale.R.val t) (Tropic.fork q7 5 (fun h => q3 - Scale.R.val t) fun h => q17)) }
                                                                       have q21 := Tropic.spot_intro q7 q20 4 (Scale.R.val t) 13 rfl rfl
                                                                       have q26 := Tropic.spot_intro q7 q20 5 (q3 - Scale.R.val t) 13 rfl rfl
                                                                       have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 (q3 - Scale.R.val t)) (@Iff.refl _) this
                                                                       have q39 := Tropic.checked q7 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) 13 rfl rfl
                                                                       have q41 := fun (q5 : ¬Tropic.Cmp q7 q8 q3 q9) => have q25 := (fun (q11 : Tropic.Promo q7 true q3 (Scale.R.val t)) => have q16 := (Tropic.Step.cmp_link _ q15 _ _
                                                                         (Tropic.Step.promo_cmp _ _ _ _ q11) (Tropic.Step.cmp_z _ _ _ _ q5) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q7 q20 1 q9 13 rfl rfl)
                                                                         (@Scale.R.mod q2.G t) q16 (Tropic.Mag.rootMark q7 q8) :); have q23 := (Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q7 q20 3 q3 13 rfl rfl) _ _ q21
                                                                         (Tropic.Step.promo_cmp _ _ _ _ q11) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 q8) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro q7 _ 1 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 3 q3 13 rfl rfl) q5 q14 _ (Tropic.Mag.plus _ _ _ _ q22 _ q23)
                                                                         (@Tropic.checked q7 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q31 := (fun (q29 : Tropic.Good q7 true true q3) =>
                                                                         have q30 := (Tropic.Step.sign_zero q7 q3 (@Cell.height_nonneg qi1 z p w (ieval d w)) q29 :); (Tropic.Step.cmp_z _ _ _ _ q5 q30 :) :); have q33 := (fun
                                                                         (q10 : ¬Tropic.Promo q7 true q3 (q3 - Scale.R.val t)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q26 q10) :);
                                                                         have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q3 _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 5 _ 13 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q7 _ 4 _ 13 rfl rfl) q3 _ (@Tropic.spot_intro q7 _ 3 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q27 :); (Tropic.Lin.finish q7 q20 true q3 true
                                                                         (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro q7 _ 3 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                         (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q28 0 (@Tropic.checked q7 q20 _ 13 rfl rfl) q31 :) :); have q34 := (Tropic.Step.promo_cmp _ _ _ _
                                                                         (Classical.byContradiction q33) :); have q35 := (Tropic.Step.cmp_link _ q15 _ _ q34 (Tropic.Step.cmp_z _ _ _ _ q5) :); have q37 := (Tropic.Mag.strong _ _ q8 _ _ _
                                                                         (Tropic.spot_intro q7 q20 1 q9 13 rfl rfl) _ _ (Tropic.spot_intro q7 q20 3 q3 13 rfl rfl) q5 q14 :); have q38 := (Tropic.Mag.weak _ _ _ q15 _ _
                                                                         (Tropic.spot_intro q7 q20 3 q3 13 rfl rfl) _ _ q26 q34 (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 q8) :);
                                                                         have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q7 q20 1 q9 13 rfl rfl) q36 q35 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) q39 :);
                                                                         (Tropic.Mag.finish _ _ q40 :)
                                                                       have q42 := Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q3) (Classical.byContradiction q41)
                                                                       have q43 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q18) (@Iff.refl _) q42
                                                                       have q45 := Tropic.Lin.radd _ _ _ _ q26 _ _ q21 _ _ (Tropic.spot_intro q7 q20 3 q3 13 rfl rfl) (Tropic.Op.subRow q7 q3 (Scale.R.val t))
                                                                       have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q18 _ (@Tropic.spot_intro q7 q20 0 q18 13 rfl rfl) q17 _
                                                                         (@Tropic.spot_intro q7 q20 6 q17 13 rfl rfl) q3 _ (Tropic.spot_intro q7 q20 3 q3 13 rfl rfl) (@Tropic.Op.subRow q7 q3 q17)))
                                                                       have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q20 _ (@Tropic.Lin.radd q7 q20 q19 _ (Tropic.spot_intro q7 q20 2 q19 13 rfl rfl) _ _ q21 q17 _
                                                                         (@Tropic.spot_intro q7 q20 6 q17 13 rfl rfl) (@Tropic.Op.subRow q7 q17 _))) _ q46
                                                                       have q69 := fun (q1 : ¬q4 = t) => have q51 := (fun (q49 : Tropic.Good q7 false false q19) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q4 t) (@Iff.mpr _ _
                                                                         (@Tropic.Op.eqSub q7 q17 _) q49)) :); have q54 := (fun (q53 : q17 = Scale.R.val t) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q4 t) q53) :); have q55 := (Tropic.Op.impApp _ _
                                                                         (@Scale.R.gap q2.G q4 t) (Iff.mpr (@Iff.refl _) q54) :); have q57 := (fun (q52 : ¬Tropic.Cmp q7 q8 q9 q19) => @Iff.mp _ (¬¬Grow q8 1 (q17 - Scale.R.val t))
                                                                         (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q52) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 1 q9 13 rfl rfl) _ _
                                                                         (Tropic.spot_intro q7 q20 2 q19 13 rfl rfl) (Classical.byContradiction q57) q14 (Tropic.Mag.rootMark q7 q8) :); have q61 := (fun (q48 : Tropic.Cmp q7 q15 q19
                                                                         (q3 - Scale.R.val t)) => have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q20 2 q19 13 rfl rfl) _ _ q26 q48 q51 (Tropic.Mag.twoMark q7 q8) :);
                                                                         have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q7 q20 1 q9 13 rfl rfl) q36 (Tropic.Step.cmp_link _ _ _ _ q48 q51) _
                                                                         (Tropic.Mag.plus _ _ _ _ q58 _ q59) (@Tropic.checked q7 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q66 := (fun (q44 : ¬Tropic.Cmp q7 q15 q19 q18) =>
                                                                         have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q20 0 q18 13 rfl rfl) q44 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q26 q61) (Tropic.Pack.spot (Nat.pow 13 0)) q62 :); have q64 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (Tropic.Lin.ofZero _ _ false q19 _ q47) _ q63 :); (Tropic.Lin.finish q7 q20 false q19 true (Tropic.Pack.spot (Nat.pow 13 2))
                                                                         (Tropic.spot_intro q7 q20 2 q19 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                         (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q64 0 (@Tropic.checked q7 q20 _ 13 rfl rfl) q51 :) :); have q67 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q66) q51 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _
                                                                         (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q43 q67 _ (@Tropic.Mag.plus q7 q20 q8 _ q58 _ (@Tropic.Mag.weak q7 q20 q8 q15 q19 _
                                                                         (Tropic.spot_intro q7 q20 2 q19 13 rfl rfl) q18 _ (Tropic.spot_intro q7 q20 0 q18 13 rfl rfl) (Classical.byContradiction q66) q51 (Tropic.Mag.twoMark q7 q8)))
                                                                         (@Tropic.checked q7 q20 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                                                                       exact Classical.byContradiction q69), fun c => ?_⟩
  rw [← le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                         let q4 := Tropic.Step.one q3
                         have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                           Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0 (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                         have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                           Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1 (Cell.lo c) 11 rfl rfl
                         have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                           Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 2 q4 11 rfl rfl
                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                         have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                         have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                         have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                           Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                         have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4 (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                         have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3 (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                         have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                           Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                         have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                           (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                         have q21 := fun (q1 : ¬0 < Cell.freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Cell.freq c)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                           (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q14 :);
                           (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                              Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl)
                              (Tropic.Step.pos_one q3) :)
                         exact Classical.byContradiction q21)), ← le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   let q2 : (Hy ℝ) := hnatCast z.n
                                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                   have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4
                                                                                     (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                                                                   exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5)))]
  exact l c

set_option maxHeartbeats 4000000 in
lemma Plays.high (h : z.Plays d t) :
    ∃ a, 0 ≤ a ∧ z.G.Mod a ∧ z.G.res a = t ∧
      ∀ c : z.Cell p, d c * c.tick ≤ a*z.n*c.lo := by
  obtain ⟨w,l⟩ : ∃ w : z.Cell p, ∀ c, Cell.height c (d c) ≤ w.height (d w) := by
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {d : Atlas.Chip (capture_3 p) → ℕ}, ∃ w, ∀ (c : Atlas.Chip
       (capture_3 p)), Nat.cast (d c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 ≤ Nat.cast (d w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := fixed ℝ
        let q24 := chip z p
        let q54 : (Hy ℝ) := hnatCast z.n
        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q119 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q117 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q115 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q114 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
          (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q20 (Rep.reidx q9 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
          (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q15.stage Type ℕ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q113 := (fun (q28 : Reidx q15.stage)
          (q29 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i)))) → ℕ) (q30 : Rep q28.stage d q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
          q2 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q15) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run i))) q31
          (Rep.reidx (Rep.reidx q5 q15) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run i))) q32 (Rep.reidx (Rep.reidx q7 q15) q28) :); have q34 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run i))) q33 (Rep.reidx (Rep.reidx q9 q15) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
          (fun i => q16 (q28.run i)) q34 (@Rep.reidx _ _ _ _ q16 q17 q28) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q35 :);
          have q106 : (∀ (q37 : Cell z p) (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))), Rep q38.stage q37 q39 → Transfer.Tr q38.stage
            (∀ (x : Obj.El q24), Cell.height x (ieval d x) ≤ Cell.height q37 (ieval d q37)) fun i => ∀ (y : Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))), Nat.cast (q29
            (q38.run i) y) * (Atlas.Chip.P y).μ / (Atlas.Chip.cell y).b / Nat.cast (q6 (q15.run (q28.run (q38.run i)))) ≤ Nat.cast (q29 (q38.run i) (q39 i)) * (Atlas.Chip.P (q39 i)).μ / (Atlas.Chip.cell (q39 i)).b / Nat.cast (q6 (q15.run
            (q28.run (q38.run i))))) := (fun (q37 : Cell z p) (q38 : Reidx q28.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run (q38.run i)))))) (q40 : Rep q38.stage q37 q39) =>
          have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q28.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q15) q28) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q28) q38) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q28) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q28) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
          (atlases z) _ (maps z) _ (fun i => q16 (q28.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q28) q38) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q45 :);
          let q85 := (ieval d q37 :); let q86 := (hnatCast q85 * Cell.tick q37 :); let q87 := (q86 / Cell.freq q37 :); have q88 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q87 q54 :);
          have q89 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q86 (Cell.freq q37) :); have q90 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q85) (Cell.tick q37) :);
          have q104 : (∀ (q47 : Cell z p) (q48 : Reidx q38.stage) (q49 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (p := q4 (q15.run (q28.run (q38.run (q48.run i))))) (q16 (q28.run (q38.run
            (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))), Rep q48.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (p := q4 (q15.run (q28.run (q38.run
            (q48.run i))))) (q16 (q28.run (q38.run (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) q47 q49 → Transfer.Tr q48.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) =>
            ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q10 (Transfer.Prog.push Unit (fun
            (ρ : Unit) => ℝ) q10 Transfer.Prog.empty (Cell.height q47 (ieval d q47))) (Cell.height q37 q85))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) =>
            ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run
            (q38.run (q48.run i))))))) (Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * PrismRaw.μ (K := (q2 (q15.run (q28.run (q38.run (q48.run i))))).K) (v := Atlas.Chip.v (q39 (q48.run i))) (toPrismRaw (Atlas.Chip.P (q39
            (q48.run i)))) / (Atlas.Chip.cell (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
            (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run
            (q38.run (q48.run i))))))) (Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * PrismRaw.μ (K := (q2 (q15.run (q28.run (q38.run (q48.run i))))).K) (v := Atlas.Chip.v (q39 (q48.run i))) (toPrismRaw (Atlas.Chip.P (q39
            (q48.run i)))) / (Atlas.Chip.cell (k₀ := q2 (q15.run (q28.run (q38.run (q48.run i))))) (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i))))))) : ℝ)) := (fun (q47 : Cell z p) (q48 : Reidx q38.stage)
          (q49 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run (q38.run (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) (q50 : Rep q48.stage q47 q49) => let q51 := (ieval d q47 :);
          let q52 := (hnatCast q51 * Cell.tick q47 :); let q53 := (q52 / Cell.freq q47 :); have q55 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q53 q54 :); have q56 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q52
          (Cell.freq q47) :); have q57 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q51) (Cell.tick q47) :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q28) q38) q48 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q15) q28) q38) q48 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q28) q38) q48 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
          (q15.run (q28.run (q38.run (q48.run i))))) (@Transfer.Prog.models_empty q48.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run (q38.run
          (q48.run i))))) q61 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run (q38.run (q48.run i))))) q62 q58 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q15) q28) q38) q48 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run (q38.run (q48.run i))))) q63 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q28.run (q38.run (q48.run i)))) q65 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q28) q38) q48) :);
          have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => Atlas.Chip (q16 (q28.run (q38.run
          (q48.run i))) (q4 (q15.run (q28.run (q38.run (q48.run i))))))) (@Transfer.Prog.models_empty q48.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q68
          (@Transfer.tr_std q48.stage Type ℕ) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q24 (fixed ℕ)) _ d _ (fun i => q29 (q38.run (q48.run i))) q69 (@Rep.reidx _ _ _ d _
          (@Rep.reidx _ _ _ d q29 q30 q38) q48) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ q47 _ q49 q70 q50 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 (fixed ℕ) d q47) _ q71 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q51 _ (fun i => q29 (q38.run (q48.run i)) (q49 i)) (@Transfer.Prog.models_empty q48.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q51) _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast q51) _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q49 i)))
          (@Transfer.Prog.models_empty q48.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tick._proof_1 qi1 z p q47) _ (@Transfer.Prog.models_push _ _ _ q24 _ q47 _ q49 q66 q50) :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick q47) _ (fun i => (Atlas.Chip.P (q49 i)).μ) q75 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q52 _ (fun i => Nat.cast (q29 (q38.run
          (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q57 _ q77) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q47) _
          (@Transfer.Prog.models_push _ _ _ q24 _ q47 _ q49 q66 q50) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq q47) _ (fun i => (Atlas.Chip.cell (q49 i)).b) q78 q79 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q53 _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q80) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q48.stage) q58) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q54 _ (fun i => Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q81 q82 :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.height q47 q51) _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q49 i)) * (Atlas.Chip.P (q49 i)).μ / (Atlas.Chip.cell (q49 i)).b / Nat.cast (q6 (q15.run (q28.run
          (q38.run (q48.run i)))))) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q83) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q24 (fixed ℕ) d q37) _
          (@Transfer.Prog.models_push _ _ _ q24 _ q37 _ _ q70 (@Rep.reidx _ q24 _ q37 q39 q40 q48)) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q85 _ (fun i => q29 (q38.run (q48.run i)) (q39 (q48.run i)))
          (@Transfer.Prog.models_empty q48.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q85) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast q85) _
          (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i)))) (@Transfer.Prog.models_empty q48.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tick._proof_1 qi1 z p q37) _
          (@Transfer.Prog.models_push _ _ _ q24 _ q37 _ _ q66 (@Rep.reidx _ q24 _ q37 q39 q40 q48)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick q37) _ (fun i => (Atlas.Chip.P (q39 (q48.run i))).μ) q94 q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q86 _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ) (@Transfer.Prog.models_empty q48.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q96) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q37) _ (@Transfer.Prog.models_push _ _ _ q24 _ q37 _ _ q66 (@Rep.reidx _ q24 _ q37 q39 q40 q48)) :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq q37) _ (fun i => (Atlas.Chip.cell (q39 (q48.run i))).b) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q87 _ (fun i => Nat.cast (q29
          (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ / (Atlas.Chip.cell (q39 (q48.run i))).b) (@Transfer.Prog.models_empty q48.stage) (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q99) :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q54 _ (fun i => Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q100 q82 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
          (Cell.height q37 q85) _ (fun i => Nat.cast (q29 (q38.run (q48.run i)) (q39 (q48.run i))) * (Atlas.Chip.P (q39 (q48.run i))).μ / (Atlas.Chip.cell (q39 (q48.run i))).b / Nat.cast (q6 (q15.run (q28.run (q38.run (q48.run i)))))) q84
          (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q101) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q102 :) :); (@Transfer.tr_all q38.stage q24 (fun i => Atlas.Chip (q16 (q28.run (q38.run i)) (q4 (q15.run (q28.run
          (q38.run i)))))) (fun c => Cell.height c (ieval d c) ≤ Cell.height q37 q85) (fun i c => Nat.cast (q29 (q38.run i) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run (q28.run (q38.run i)))) ≤ Nat.cast (q29
          (q38.run i) (q39 i)) * (Atlas.Chip.P (q39 i)).μ / (Atlas.Chip.cell (q39 i)).b / Nat.cast (q6 (q15.run (q28.run (q38.run i))))) q46 q104 :) :); have q107 := (Transfer.tr_ex q24 _ (fun w => ∀ (c : Cell z p), Cell.height c
          (ieval d c) ≤ Cell.height w (ieval d w)) (fun i w => ∀ (c : Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))), Nat.cast (q29 i c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run (q28.run i))) ≤ Nat.cast
          (q29 i w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast (q6 (q15.run (q28.run i)))) q36 q106 :);
          have q111 : (∀ (q108 : ShelfModel.Sample), ∃ w, ∀ (c : Atlas.Chip (q16 (q28.run q108) (q4 (q15.run (q28.run q108))))), Nat.cast (q29 q108 c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast (q6 (q15.run
            (q28.run q108))) ≤ Nat.cast (q29 q108 w) * (Atlas.Chip.P w).μ / (Atlas.Chip.cell w).b / Nat.cast (q6 (q15.run (q28.run q108)))) := (fun (q108 : ShelfModel.Sample) => let q109 := (q15.run (q28.run q108) :); (@q0 (q2 q109)
          (q4 q109) (q6 q109) (q8 q109) (q16 (q28.run q108)) (q29 q108) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q107 q111) :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q27 q113 :) :); (Transfer.discharge _ _
          (atlases z) _ _ q14 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type Nat.Primes) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q121 :)
        exact Transfer.doneClose _ _ q123); clear p d high h; intro capture p capture capture capture d); exact Finite.exists_max _
  have := h w
  refine ⟨w.height (d w)*(1+z.dust p), by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q2 := dust z p
                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                           let q5 := Tropic.Step.one q4
                                           have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => 1 + q2) }) 0 q5 7 rfl rfl
                                           have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => 1 + q2) }) 1 q2 7 rfl rfl
                                           have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q2) fun h => 1 + q2) }) 2 (1 + q2) 7 rfl rfl
                                           have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (@Eq.refl (Obj.El (fixed ℝ)) (1 + q2))
                                           have q10 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q9)
                                           have q13 := fun (q11 : ¬Tropic.Good q4 true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@dust_fine qi1 z p))
                                             (Tropic.Step.sign_cover _ _ q11)
                                           have q14 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 (Classical.byContradiction q13)
                                           have q21 := fun (q1 : ¬0 ≤ Cell.height w (ieval d w) * (1 + q2)) => have q17 := (fun (q15 : Tropic.Good q4 true false (1 + q2)) => have q16 := (Tropic.Step.prod_sign q4 (Cell.height w (ieval d w))
                                             (1 + q2) (Cell.height w (ieval d w) * (1 + q2)) rfl false false (@Cell.height_nonneg qi1 z p w (ieval d w)) q15 :); (q1 q16 :) :); have q18 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q8
                                             (Tropic.Step.sign_cover _ _ q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q18 :);
                                             (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q10 _ q19) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.pos_one q4) :)
                                           exact Classical.byContradiction q21), by (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1
                                                                                     let q2 := z.toSettings
                                                                                     let q3 := Cell.height w (ieval d w)
                                                                                     let q4 := dust z p
                                                                                     let q5 := 1 + q4
                                                                                     let q6 := q3 * q5
                                                                                     have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                                     let q10 := Tropic.Step.one q9
                                                                                     have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q2.bar q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                     have q12 := Tropic.Step.cmp_link q9 (Scale.v q2.r) q2.bar q10 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                                     let q13 := Scale.v q2.G
                                                                                     let q14 : (Hy ℝ) := hnatCast q2.n
                                                                                     let q15 := q14⁻¹
                                                                                     let q16 := Tropic.Op.sub q9 (hexp (-q14)) q15
                                                                                     let q17 := Tropic.Op.sub q9 q4 (hexp (-q14))
                                                                                     let q18 : (Tropic.Basis q9) := { base := 35, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q6)
                                                                                                                        fun h => q3)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q5) fun h => q3 - Scale.R.val t) (Tropic.fork q9 5 (fun h =>
                                                                                                                        q14) fun h => q15))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => hnatCast q2.T) (Tropic.fork q9 8 (fun h =>
                                                                                       hnatCast q2.T ^ 4) fun h => q16)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.R.val t) fun h => q17) (Tropic.fork q9 12 (fun h => hexp (-q14))
                                                                                       fun h => q4))) }
                                                                                     have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl)
                                                                                     have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q19) 4
                                                                                     have q22 := Tropic.spot_intro q9 q18 4 (q3 - Scale.R.val t) 35 rfl rfl
                                                                                     have q24 := Tropic.spot_intro q9 q18 10 (Scale.R.val t) 35 rfl rfl
                                                                                     have q26 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.sharp) q14 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                                                                                     have q27 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q18 5 q14 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) rfl
                                                                                       (Tropic.Step.cmp_z _ _ _ _ q26)
                                                                                     have q28 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q27)
                                                                                     let q32 := Tropic.Step.two q9
                                                                                     have q35 := Tropic.spot_intro q9 q18 7 (hnatCast q2.T) 35 rfl rfl
                                                                                     have q36 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.sharp) (hnatCast q2.T) q10) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                                                                                     have q37 := Tropic.Mag.ofPow _ _ _ _ q35 _ _ (@Tropic.spot_intro q9 q18 8 _ 35 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                     have q38 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q37)
                                                                                     have q42 := fun (q40 : (Tropic.Good q9 false false (hnatCast q2.T ^ 4) :)) => Tropic.Step.cmp_z _ _ _ _ q36 (@Iff.mp _ _
                                                                                       (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q40)
                                                                                     have q43 := Tropic.Mag.strong _ _ q13 _ _ _ (@Tropic.spot_intro q9 q18 8 _ 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 5 q14 35 rfl rfl) q26 q42
                                                                                     have q44 := Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.times q9 q18 q13 _ (@Tropic.Mag.strong q9 q18 q13 _ q10 _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ q35 q36 q12) 4)
                                                                                     have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (@Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) q4 _ (@Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) (@Tropic.Op.subRow q9 q4 _))) _ (@Tropic.Lin.rzNeg q9 q18 _
                                                                                       (@Tropic.Lin.radd q9 q18 q16 _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) (@Tropic.Op.subRow q9 _ q15)))
                                                                                     have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 q10 _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) q4 _
                                                                                       (@Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) rfl)) _ q47
                                                                                     have q50 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q19)
                                                                                     have q64 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) q4 _ (@Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) (@Tropic.Op.subRow q9 q4 _)) _
                                                                                       (@Tropic.Lin.radd q9 q18 q16 _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) (@Tropic.Op.subRow q9 _ q15)))
                                                                                     have q67 := fun (q65 : ¬Tropic.Good q9 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q9 true true q4) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q4)
                                                                                       (@And.left _ _ (@dust_fine qi1 z p)) (Tropic.Step.sign_cover _ _ q65)
                                                                                     have q68 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) (Classical.byContradiction q67)
                                                                                     have q69 := Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.spot (Nat.pow 35 13)) q68
                                                                                     have q71 := @Iff.mp _ (Tropic.Good q9 true true q16) (@Tropic.Op.leSub q9 _ q15) (@And.right _ _ (@And.right _ _ (@dust_fine qi1 z p)))
                                                                                     have q72 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q71
                                                                                     have q75 := @Iff.mp _ (Tropic.Good q9 true true q17) (@Tropic.Op.leSub q9 q4 _) (@And.left _ _ (@And.right _ _ (@dust_fine qi1 z p)))
                                                                                     have q99 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 q17 _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) (@Tropic.Op.subRow q9 q4 _)) _
                                                                                       (@Tropic.Lin.radd q9 q18 q16 _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q9 q18 12 _ 35 rfl rfl) (@Tropic.Op.subRow q9 _ q15)))
                                                                                     have q100 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q18 13 q4 35 rfl rfl) (Classical.byContradiction q67)
                                                                                     have q101 := Tropic.Lin.plus _ _ _ _ _ q99 (Tropic.Pack.spot (Nat.pow 35 13)) q100
                                                                                     have q102 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) q75
                                                                                     have q143 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
                                                                                       (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 35 9))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 1))) 35 rfl rfl
                                                                                     have q170 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
                                                                                       (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 35 6))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 9)) 1))) 35 rfl rfl
                                                                                     have q177 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 4) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 35 9))))))))) 35 rfl rfl
                                                                                     have q179 := fun (q1 : ¬Scale.Mod q2.G q6) => have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.ofUnit q9 q18 q13 _ (@Tropic.Mag.ofMul q9 q18 q3 _
                                                                                       (@Tropic.spot_intro q9 q18 2 q3 35 rfl rfl) q5 _ (@Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) q6 _ (@Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) rfl
                                                                                       (@Tropic.Step.cmp_z q9 q13 q6 q10 q1))) :); have q31 := (fun (q29 : Tropic.Good q9 false false q3) => Tropic.Step.cmp_z q9 q13 q6 q10 q1
                                                                                       (Tropic.Step.prod_left q9 q3 q5 q6 rfl q29) :); have q51 := (Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.ofUnit q9 q18 q13 _
                                                                                       (@Tropic.Mag.ofMul q9 q18 q3 _ (Tropic.spot_intro q9 q18 2 q3 35 rfl rfl) q5 _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) q6 _
                                                                                       (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q13 q6 q10 q1))) :); have q54 := (fun (q52 : Tropic.Good q9 false false q5) =>
                                                                                       Tropic.Step.cmp_z q9 q13 q6 q10 q1 (Tropic.Step.prod_right q9 q3 q5 q6 rfl q52) :); have q115 := (fun (q25 : Tropic.Promo q9 true q3 (Scale.R.val t)) =>
                                                                                       have q33 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q25) q31 :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) (@Scale.R.mod q2.G t) q33 (Tropic.Mag.rootMark q9 q13) :); have q39 := (Tropic.Mag.plus _ _ _ _ q28 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q34 _ q38) :); have q45 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q18 2 q3 35 rfl rfl) _ _ q24
                                                                                       (Tropic.Step.promo_cmp _ _ _ _ q25) q31 (Tropic.Mag.twoMark q9 q13) :); have q58 := (fun (q49 : Tropic.Cmp q9 q32 q5 q10) =>
                                                                                       have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) q49 q54
                                                                                       (Tropic.Mag.twoMark q9 q13) :); have q56 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q45 _ q55) :);
                                                                                       have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q51 _ q56) (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :);
                                                                                       have q59 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ false q5 _ q48) (Tropic.Pack.spot (Nat.pow 35 0)) q59 :); have q84 := (fun (q61 : Tropic.Cmp q9 q32 q5 q17) =>
                                                                                       have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) q61 q54
                                                                                       (Tropic.Mag.twoMark q9 q13) :); have q77 := (fun (q74 : Tropic.Good q9 true false q17) => Tropic.Step.cmp_link _ _ _ _ q61 q54
                                                                                       (Tropic.Step.sign_zero _ _ q74 q75) :); have q79 := (fun (q63 : ¬Tropic.Cmp q9 q32 q17 q15) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q63 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q70
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q72 :); (Tropic.Lin.finish q9 q18 true q17 false (Tropic.Pack.spot (Nat.pow 35 11))
                                                                                       (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q69 _ q73) 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q77 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) (Classical.byContradiction q79)
                                                                                       (Tropic.Step.cmp_link _ _ _ _ q61 q54) (Tropic.Mag.twoMark q9 q13) :); have q81 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q62 _ q80) :);
                                                                                       have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q39) _ (Tropic.Mag.plus _ _ _ _ q44 _ q81) :);
                                                                                       have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q82
                                                                                       (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                       (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) q84 :); have q90 := (fun (q86 : Tropic.Cmp q9 q32 q5 q15) => have q87 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.plus q9 q18 q13 _ q38 _ q43) _ (@Tropic.Mag.plus q9 q18 q13 _ (@Tropic.Mag.times q9 q18 q13 _ (@Tropic.Mag.strong q9 q18 q13 _ q10 _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ q35 q36 q12) 4) _ (@Tropic.Mag.plus q9 q18 q13 _ q45 _ (@Tropic.Mag.weak q9 q18 q13 q32 q5 _
                                                                                       (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q86 q54 (Tropic.Mag.twoMark q9 q13)))) :);
                                                                                       have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 q13 _ q21 _ (@Tropic.Mag.plus q9 q18 q13 _ q28 _ q34)) _ q87 :);
                                                                                       have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q88
                                                                                       (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q90 :); have q96 := (fun (q46 : ¬Tropic.Cmp q9 q32 q5 q16) =>
                                                                                       have q92 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q46 :); have q93 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 35 6)) q91 (Tropic.Pack.spot (Nat.pow 35 9)) q92 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) q85 _ q93 :); (Tropic.Lin.finish q9 q18 false q5 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl)
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                                       (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 35 12))))))) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q94) 0
                                                                                       (@Tropic.checked q9 q18 _ 35 rfl rfl) q54 :) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) (Classical.byContradiction q96) q54 (Tropic.Mag.twoMark q9 q13) :); have q107 := (fun
                                                                                       (q105 : Tropic.Good q9 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q96) q54 (Tropic.Step.sign_zero _ _ q105 q71) :);
                                                                                       have q109 := (fun (q98 : ¬Tropic.Cmp q9 q32 q16 q15) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q98 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q102
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q103 :); (Tropic.Lin.finish q9 q18 true q16 false (Tropic.Pack.spot (Nat.pow 35 9))
                                                                                       (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q107 :) :); have q110 := (Tropic.Step.cmp_link _ _ _ _
                                                                                       (Classical.byContradiction q96) q54 :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) (Classical.byContradiction q109) q110 (Tropic.Mag.twoMark q9 q13) :);
                                                                                       have q112 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.plus _ _ _ _ q97 _ q111) :); have q113 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q21 _ q39) _ (Tropic.Mag.plus _ _ _ _ q44 _ q112) :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q113 (@Tropic.checked q9 q18 _ 35 rfl rfl) :);
                                                                                       (Tropic.Mag.finish _ _ q114 :) :); have q121 := (fun (q118 : Tropic.Good q9 true true q3) => have q119 := (Tropic.Step.sign_zero q9 q3
                                                                                       (@Cell.height_nonneg qi1 z p w (ieval d w)) q118 :); (Tropic.Step.cmp_z q9 q13 q6 q10 q1 (Tropic.Step.prod_left q9 q3 q5 q6 rfl q119) :) :);
                                                                                       have q123 := (fun (q23 : ¬Tropic.Promo q9 true q3 (q3 - Scale.R.val t)) => have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 35 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q24 q115) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))
                                                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q22 q23) :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ q3 _
                                                                                       (@Tropic.Lin.radd q9 q18 _ _ q22 _ _ (@Tropic.spot_intro q9 q18 10 _ 35 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 2 q3 35 rfl rfl)
                                                                                       (@Tropic.Op.subRow q9 q3 _))) _ q116 :); (Tropic.Lin.finish q9 q18 true q3 true (Tropic.Pack.spot (Nat.pow 35 2))
                                                                                       (Tropic.spot_intro q9 q18 2 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) q117 0 (@Tropic.checked q9 q18 _ 35 rfl rfl) q121 :) :);
                                                                                       have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q125 := (Tropic.Mag.strong _ _ q13 _ _ _ q22 _ _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ q32 _ _ q124 q31) :);
                                                                                       have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.plus q9 q18 q13 _ q28 _ q38) :); have q127 := (Tropic.Mag.weak _ _ _ q32 _ _
                                                                                       (Tropic.spot_intro q9 q18 2 q3 35 rfl rfl) _ _ q22 q124 q31 (Tropic.Mag.twoMark q9 q13) :); have q132 := (fun (q129 : Tropic.Cmp q9 q32 q5 q10) =>
                                                                                       have q130 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q9 q18 q13 _ q125 _ (@Tropic.Mag.plus q9 q18 q13 _ q127 _
                                                                                       (@Tropic.Mag.weak q9 q18 q13 q32 q5 _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) q129 q54
                                                                                       (Tropic.Mag.twoMark q9 q13)))) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q130 (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
                                                                                       have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) q132 :); have q134 := (Tropic.Lin.plus _ _ _ _ _
                                                                                       (Tropic.Lin.ofZero _ _ false q5 _ q48) (Tropic.Pack.spot (Nat.pow 35 0)) q133 :); have q150 := (fun (q135 : Tropic.Cmp q9 q32 q5 q17) =>
                                                                                       have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) q135 q54
                                                                                       (Tropic.Mag.twoMark q9 q13) :); have q140 := (fun (q138 : Tropic.Good q9 true false q17) => Tropic.Step.cmp_link _ _ _ _ q135 q54
                                                                                       (Tropic.Step.sign_zero _ _ q138 q75) :); have q145 := (fun (q137 : ¬Tropic.Cmp q9 q32 q17 q15) => have q141 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q137 :); have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q141
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q72 :); (Tropic.Lin.finish q9 q18 true q17 false (Tropic.Pack.spot (Nat.pow 35 11))
                                                                                       (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q69 _ q142) 0 q143 q140 :) :); have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) (Classical.byContradiction q145) (Tropic.Step.cmp_link _ _ _ _ q135 q54) (Tropic.Mag.twoMark q9 q13) :);
                                                                                       have q147 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q136 _ q146) :); have q148 := (Tropic.Mag.plus _ _ _ _
                                                                                       (Tropic.Mag.plus _ _ _ _ q21 _ q126) _ (Tropic.Mag.plus _ _ _ _ q44 _ q147) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q148 (@Tropic.checked q9 q18 _ 35 rfl rfl) :);
                                                                                       (Tropic.Mag.finish _ _ q149 :) :); have q151 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 11 q17 35 rfl rfl) q150 :);
                                                                                       have q156 := (fun (q152 : Tropic.Cmp q9 q32 q5 q15) => have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 q13 _ q38 _ q43) _
                                                                                       (@Tropic.Mag.plus q9 q18 q13 _ (@Tropic.Mag.times q9 q18 q13 _ (@Tropic.Mag.strong q9 q18 q13 _ q10 _
                                                                                       (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ q35 q36 q12) 4) _ (@Tropic.Mag.plus q9 q18 q13 _ q127 _ (@Tropic.Mag.weak q9 q18 q13 q32 q5 _
                                                                                       (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) q15 _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q152 q54 (Tropic.Mag.twoMark q9 q13)))) :);
                                                                                       have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q18 q13 _ q21 _ (@Tropic.Mag.plus q9 q18 q13 _ q125 _ q28)) _ q153 :);
                                                                                       have q155 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q154
                                                                                       (@Tropic.checked q9 q18 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q156 :); have q162 := (fun (q128 : ¬Tropic.Cmp q9 q32 q5 q16) =>
                                                                                       have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) q128 :); have q159 := (Tropic.Lin.plus _ _ _ _
                                                                                       (Tropic.Pack.spot (Nat.pow 35 6)) q157 (Tropic.Pack.spot (Nat.pow 35 9)) q158 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) q151 _ q159 :); (Tropic.Lin.finish q9 q18 false q5 false (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl)
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                                                                       (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))))
                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                                                                                       (Tropic.Pack.spot (Nat.pow 35 12))))))) (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q160) 0
                                                                                       (@Tropic.checked q9 q18 _ 35 rfl rfl) q54 :) :); have q163 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q5 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) (Classical.byContradiction q162) q54 (Tropic.Mag.twoMark q9 q13) :); have q167 := (fun
                                                                                       (q165 : Tropic.Good q9 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q162) q54 (Tropic.Step.sign_zero _ _ q165 q71) :);
                                                                                       have q172 := (fun (q164 : ¬Tropic.Cmp q9 q32 q16 q15) => have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                       (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl) q164 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q102
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q168 :); (Tropic.Lin.finish q9 q18 true q16 false (Tropic.Pack.spot (Nat.pow 35 9))
                                                                                       (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                       (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.spot
                                                                                       (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))
                                                                                       (Tropic.Lin.plus _ _ _ _ _ q101 _ q169) 0 q170 q167 :) :); have q173 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q162) q54 :);
                                                                                       have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 9 q16 35 rfl rfl) _ _ (Tropic.spot_intro q9 q18 6 q15 35 rfl rfl)
                                                                                       (Classical.byContradiction q172) q173 (Tropic.Mag.twoMark q9 q13) :); have q175 := (Tropic.Mag.plus _ _ _ _ q127 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q163 _ q174) :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q126) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q44 _ q175) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 0 q10 35 rfl rfl) _ _
                                                                                       (Tropic.spot_intro q9 q18 1 q6 35 rfl rfl) q1 q12 _ q176 q177 :); (Tropic.Mag.finish _ _ q178 :)
                                                                                     exact Classical.byContradiction q179), ?_, fun c => ?_⟩
  · rw [mul_add]; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q2 := z.toSettings
                   let q3 := Cell.height w (ieval d w)
                   let q4 := dust z p
                   let q5 := q3 * q4
                   let q6 := q3 * 1 + q5
                   let q7 := Scale.res q2.G q6
                   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                   let q11 := Scale.v q2.G
                   let q12 := Tropic.Step.one q10
                   let q15 := q3 - Scale.R.val t
                   let q19 := Scale.R.val q7
                   let q20 := q6 - q19
                   let q22 := Tropic.Step.two q10
                   have q23 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q10 q3 q12 (q3 * 1) rfl) (Tropic.Op.oneRow q10)
                   let q24 := Tropic.Op.sub q10 q19 (Scale.R.val t)
                   let q25 : (Hy ℝ) := hnatCast q2.n
                   let q26 : (Tropic.Basis q10) := { base := 35, env := Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q20) fun h => q12) (Tropic.fork q10 2 (fun h => q24) (Tropic.fork q10 3 (fun h =>
                                                       Scale.R.val t) fun h => q19))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q3 * 1) fun h => q3) (Tropic.fork q10 7 (fun h => q5) (Tropic.fork q10 8 (fun h => q6) fun h =>
                                                       Tropic.Step.cost q10 q11)))) (Tropic.fork q10 14 (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q11) fun h => hnatCast q2.T ^ 4) (Tropic.fork q10 12 (fun h => q25)
                     (Tropic.fork q10 13 (fun h => q4) fun h => q25⁻¹))) (Tropic.fork q10 16 (Tropic.fork q10 15 (fun h => hnatCast q2.T) fun h => Tropic.Op.sub q10 q4 (hexp (-q25))) (Tropic.fork q10 17 (fun h => hexp (-q25))
                     (Tropic.fork q10 18 (fun h => Tropic.Op.sub q10 (hexp (-q25)) q25⁻¹) fun h => q15)))) }
                   have q27 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q26 5 (q3 * 1) 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q23
                   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q15 _ (@Tropic.spot_intro q10 _ 19 q15 35 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 35 rfl rfl) q3 _ (@Tropic.spot_intro q10 _ 6 q3 35 rfl rfl)
                     (@Tropic.Op.subRow q10 q3 _)) _ (Tropic.Lin.rzNeg _ _ _ q27)
                   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q26 5 (q3 * 1) 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) rfl
                   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (@Tropic.Lin.rzNeg q10 q26 _ (@Tropic.Lin.radd q10 q26 q20 _ (@Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q19 _ (@Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (@Tropic.Op.subRow q10 q6 q19)))
                   have q31 := Tropic.Lin.ofZero _ _ false q19 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
                   have q32 := Tropic.spot_intro q10 q26 3 (Scale.R.val t) 35 rfl rfl
                   have q36 := Tropic.Lin.ofZero _ _ false (Scale.R.val t) _ (@Tropic.Lin.rzNeg q10 q26 _ (@Tropic.Lin.radd q10 q26 q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ q32 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl)
                     (@Tropic.Op.subRow q10 q3 _)))
                   have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Op.subRow q10 q3 (Scale.R.val t))
                   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q26 _ (@Tropic.Lin.radd q10 q26 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ q32 q19 _ (@Tropic.spot_intro q10 q26 4 q19 35 rfl rfl)
                     (@Tropic.Op.subRow q10 q19 _))) _ q47
                   have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q10 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q30)
                   have q57 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                   have q58 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q2.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                   have q59 := Tropic.Step.cmp_link q10 (Scale.v q2.r) q2.bar q12 (And.left q57) (Tropic.Step.cmp_z _ _ _ _ q58)
                   let q70 := Scale.v q2.sharp
                   have q71 := @Iff.mp _ (¬Tropic.Cmp q10 q70 (hnatCast q2.T) q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
                   have q73 := fun (q69 : (Tropic.Good q10 false false (hnatCast q2.T ^ 4) :)) => have q72 := (@Iff.mp (Tropic.Good q10 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q10 false false (hnatCast q2.T))
                     (@Tropic.Step.pow_zero_link q10 _ _ 3 rfl) q69 :); (Tropic.Step.cmp_z _ _ _ _ q71 q72 :)
                   have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl)
                   have q75 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q70 _ q74) 4
                   have q76 := Tropic.Mag.ofUnit _ _ q70 _ (Tropic.Mag.negUnit _ _ _ q74)
                   have q78 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q74)
                   have q79 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.h) q11 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q57))
                   have q80 := Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q79)
                   have q86 := @Iff.mp _ (¬Tropic.Cmp q10 q22 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                   have q87 := Tropic.checked q10 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) 35 rfl rfl
                   have q89 := fun (q77 : Tropic.Cmp q10 q22 (Tropic.Step.cost q10 q11) q12) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q77 q80
                     (Tropic.Mag.rootMark q10 q22) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q78 _ q81) (@Tropic.checked q10 q26 _ 35 rfl rfl) :);
                     have q83 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q10 q26 q22 q22 q11 _
                     (Tropic.spot_intro q10 q26 10 q11 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.rootMark q10 q22)) :);
                     have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q74) _ q84 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 10 q11 35 rfl rfl) q86 q59 _ q85 q87 :); (Tropic.Mag.finish _ _ q88 :)
                   have q90 := Tropic.Mag.weak _ _ _ q22 _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 10 q11 35 rfl rfl) (Tropic.Step.cost_ub _ _ q89) q80 (Tropic.Mag.twoMark q10 q70)
                   have q91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 10 q11 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q79)
                     (Tropic.Mag.rootMark q10 q70)
                   have q92 := Tropic.Mag.plus _ _ _ _ q76 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91)
                   have q93 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 q26 9 _ 35 rfl rfl) _ q92 (@Tropic.checked q10 q26 _ 35 rfl rfl)
                   have q97 := fun (q95 : Tropic.Good q10 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q10 true true q4) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) (@And.left _ _ (@dust_fine qi1 z p))
                     (Tropic.Step.of_zero q10 q4 true q95)
                   have q100 := @Iff.mp _ (¬Tropic.Cmp q10 q70 q25 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
                   have q101 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q100)
                   have q102 := Tropic.Mag.ofUnit _ _ q70 _ (Tropic.Mag.negUnit _ _ _ q101)
                   have q106 := Tropic.Mag.ofUnit _ _ q70 _ (@Tropic.Mag.negUnit q10 q26 _ (@Tropic.Mag.ofPow q10 q26 _ _ (@Tropic.spot_intro q10 q26 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) 4 rfl
                     (@Tropic.Step.cmp_z q10 q70 _ q12 q71)))
                   have q107 := Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.times q10 q26 q70 _ (@Tropic.Mag.strong q10 q26 q70 q70 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _
                     (@Tropic.spot_intro q10 q26 15 _ 35 rfl rfl) q71 q59) 4)
                   have q109 := Tropic.Lin.ofZero _ _ true q4 _ (@Tropic.Lin.rzPlus q10 q26 _ (@Tropic.Lin.radd q10 q26 _ _ (@Tropic.spot_intro q10 q26 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q26 17 _ 35 rfl rfl) q4 _
                     (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) (@Tropic.Op.subRow q10 q4 _)) _ (@Tropic.Lin.radd q10 q26 _ _ (@Tropic.spot_intro q10 q26 18 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) _ _
                     (@Tropic.spot_intro q10 q26 17 _ 35 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                   have q110 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q4 (hexp (-q25)))) (@Tropic.Op.leSub q10 q4 _) (@And.left _ _ (@And.right _ _ (@dust_fine qi1 z p)))
                   have q111 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q10 q26 16 _ 35 rfl rfl) q110
                   have q112 := Tropic.Lin.plus _ _ _ _ _ q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))) q111
                   have q114 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (hexp (-q25)) q25⁻¹)) (@Tropic.Op.leSub q10 _ _) (@And.right _ _ (@And.right _ _ (@dust_fine qi1 z p)))
                   have q115 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q10 q26 18 _ 35 rfl rfl) q114
                   have q118 := fun (q108 : ¬Tropic.Cmp q10 q22 q4 q25⁻¹) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) q108 :); have q116 := (Tropic.Lin.plus _ _ _ _
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q115 :);
                     (Tropic.Lin.finish q10 q26 true q4 true (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot
                        (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) (@And.left _ _
                     (@dust_fine qi1 z p))) :)
                   have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) (Classical.byContradiction q118) q97 (Tropic.Mag.twoMark q10 q70)
                   have q130 := fun (q128 : ¬Tropic.Good q10 true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q10 true true q4) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) (@And.left _ _ (@dust_fine qi1 z p))
                     (Tropic.Step.sign_cover _ _ q128)
                   have q131 := Tropic.Step.prod_sign q10 q3 q4 q5 rfl false false (@Cell.height_nonneg qi1 z p w (ieval d w)) (Classical.byContradiction q130)
                   have q138 := Tropic.Mag.ofUnit _ _ q11 _ (@Tropic.Mag.negUnit q10 q26 _ (@Tropic.Mag.ofPow q10 q26 _ _ (@Tropic.spot_intro q10 q26 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) 4 rfl
                     (@Tropic.Step.cmp_z q10 q70 _ q12 q71)))
                   have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q26 q11 _ (Tropic.Mag.negUnit _ _ _ q101)) _ q138
                   have q142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q10 q26 q11 q70 _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) q25 _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73) _ (@Tropic.Mag.times q10 q26 q11 _
                     (@Tropic.Mag.strong q10 q26 q11 q70 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q26 15 _ 35 rfl rfl) q71 q59) 4)
                   have q157 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) (Classical.byContradiction q118) q97 (Tropic.Mag.twoMark q10 q11)
                   have q163 := Tropic.Lin.ofGood _ _ _ q3 false _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q131
                   have q215 := Tropic.Lin.ofZero _ _ false q24 _ (@Tropic.Lin.rzNeg q10 q26 _ (@Tropic.Lin.radd q10 q26 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ q32 q19 _ (@Tropic.spot_intro q10 q26 4 q19 35 rfl rfl)
                     (@Tropic.Op.subRow q10 q19 _)))
                   have q232 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q26 q70 _ (@Tropic.Mag.strong q10 q26 q70 q70 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _
                     (@Tropic.spot_intro q10 q26 15 _ 35 rfl rfl) q71 q59) 4) _ q119
                   have q238 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q10 q26 _ (@Tropic.Lin.rzNeg q10 q26 _ q29) _ (@Tropic.Lin.radd q10 q26 q20 _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q19 _
                     (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (@Tropic.Op.subRow q10 q6 q19)))
                   have q278 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q11 _ q74) 4
                   have q487 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q15) (@Iff.refl _) this
                   have q488 := Tropic.checked q10 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
                     (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 15)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 1)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 35 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))))) 35 rfl rfl
                   have q516 := fun (q1 : ¬q7 = t) => have q40 := (fun (q38 : Tropic.Good q10 false false q24) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q7 t) (@Iff.mpr _ _ (@Tropic.Op.eqSub q10 q19 _) q38)) :); have q53 := (fun
                     (q52 : q19 = Scale.R.val t) => q1 (@Iff.mpr _ _ (@RTrop.eq _ q7 t) q52) :); have q54 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2.G q7 t) (Iff.mpr (@Iff.refl _) q53) :); have q56 := (fun
                     (q51 : ¬Tropic.Cmp q10 q11 q12 q24) => @Iff.mp _ (¬¬Grow q11 1 (q19 - Scale.R.val t)) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Classical.byContradiction q56) q59 (Tropic.Mag.rootMark q10 q11) :); have q63 := (fun (q50 : Tropic.Cmp q10 q22 q24 q15) =>
                     have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q50 q40 (Tropic.Mag.twoMark q10 q11) :);
                     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ _ _ _ q50 q40) _
                     (Tropic.Mag.plus _ _ _ _ q60 _ q61) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q63 :);
                     have q65 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q64 :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Classical.byContradiction q56) q59 q93 :); have q213 := (fun (q34 : Tropic.Cmp q10 q22 q24 (Scale.R.val t)) =>
                     have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) (Tropic.Step.cmp_link _ _ _ _ q34 q40) q93 :); have q104 := (Tropic.Mag.plus _ _ _ _ q99 _ q102 :);
                     have q161 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) (Tropic.Step.cmp_link _ _ _ _ q34 q40) (Tropic.Mag.rootMark q10 q11) :); have q203 := (fun
                     (q41 : ¬Tropic.Good q10 false false q3) => have q98 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl (Tropic.Step.prod_nz q10 q3 q4 q5 rfl q41 q97) :); have q103 := (Tropic.Mag.ofUnit _ _ q70 _ q98 :); have q105 := (Tropic.Mag.plus _ _ _ _
                     (Tropic.Mag.plus _ _ _ _ q75 _ q94) _ (Tropic.Mag.plus _ _ _ _ q103 _ q104) :); have q134 := (fun (q127 : Tropic.Good q10 true true q3) => have q132 := (Tropic.Step.prod_sign q10 q3 q4 q5 rfl true false q127
                     (Classical.byContradiction q130) :); (Tropic.Step.prod_nz q10 q3 q4 q5 rfl q41 q97 (Tropic.Step.sign_zero _ _ q131 q132) :) :); have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q98) _ q139 :);
                     have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.times q10 q26 q11 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q74) 4) _ q60) _ q140 :); have q145 := (fun (q66 : Tropic.Cmp q10 q22 q24 q5) =>
                     have q123 := (fun (q68 : Tropic.Promo q10 true q3 (Scale.R.val t)) => have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.plus q10 q26 q70 _ (@Tropic.Mag.weak q10 q26 q70 q22 q3 _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (@Tropic.Step.promo_cmp q10 q3 _ _ q68) q41 (Tropic.Mag.twoMark q10 q70)) _ (@Tropic.Mag.weak q10 q26 q70 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q66 q40 (Tropic.Mag.twoMark q10 q70))) :); have q121 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q107 _ q120) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q73 _ q121 (@Tropic.checked q10 q26 _ 35 rfl rfl) :);
                     (Tropic.Mag.finish _ _ q122 :) :); have q136 := (fun (q67 : ¬Tropic.Promo q10 true q3 q15) => have q124 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q67 :);
                     have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q123) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q124 :);
                     have q126 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ q47) _ q125 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) q126 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q134 :) :); have q137 := (Tropic.Step.promo_cmp _ _ _ _
                     (Classical.byContradiction q136) :); have q143 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q22 q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 14 (q25⁻¹) 35 rfl rfl) (Classical.byContradiction q118) q97 (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q22 q3 _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q137 q41 (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q66 q40 (Tropic.Mag.twoMark q10 q11)))) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ q22 _ _ q137 q41) _ (Tropic.Mag.plus _ _ _ _ q141 _ q143)
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q145 :); have q150 := (fun
                     (q46 : ¬Tropic.Cmp q10 q22 q24 q20) => have q147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q46 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 7))) q146 (Tropic.Pack.spot (Nat.pow 35 0)) q147 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q148) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q150) q40 :); have q153 := (fun (q45 : ¬Tropic.Cmp q10 q11 q12 q20) => have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q45 q151 _ (@Tropic.Mag.plus q10 q26 q11 _ q60 _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q20 _
                     (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) (Classical.byContradiction q150) q40 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q152 :) :); have q155 := (fun
                     (q44 : Tropic.Cmp q10 q11 q6 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q6) q44) (Classical.byContradiction q153) :);
                     have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.times q10 q26 q11 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q74) 4) _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q98)) _
                     (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) (Tropic.Step.cmp_link _ _ _ _ q34 q40)
                     (Tropic.Mag.rootMark q10 q11)) _ q139) :); have q168 := (fun (q162 : ¬Tropic.Promo q10 true q3 q6) => have q164 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q162 :);
                     have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q164 :); have q166 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _
                     (@Tropic.Lin.rzPlus q10 q26 _ q27 _ (@Tropic.Lin.rzNeg q10 q26 _ q29))) _ q165 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8))))) q166 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q134 :) :); have q169 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q168) :); have q172 := (fun
                     (q160 : Tropic.Cmp q10 q22 q6 (Scale.R.val t)) => have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ q32 q160 (Tropic.Step.cmp_link _ q22 _ _ q169 q41)
                     (Tropic.Mag.twoMark q10 q11) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q155 q59 _
                     (Tropic.Mag.plus _ _ _ _ q161 _ q170) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :) :); have q173 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q6 _
                     (@Tropic.Lin.rzPlus q10 q26 _ q47 _ (@Tropic.Lin.rzPlus q10 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q172) :);
                     have q177 := (fun (q174 : Tropic.Promo q10 true q6 q15) => have q175 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q22 _ _ q169 q41) :);
                     have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q175 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.strong q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q155 q59) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q174) (Tropic.Step.cmp_link _ q22 _ _ q169 q41) (Tropic.Mag.twoMark q10 q11)))
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :); have q178 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q177 :);
                     have q181 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q168) :); have q183 := (fun (q159 : ¬Tropic.Cmp q10 q22 q6 q5) => have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q159 :); have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q179 :);
                     (Tropic.Lin.finish q10 q26 true q6 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
                     (Tropic.Lin.plus _ _ _ _ _ q173 _ q180) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q181 :) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) (Classical.byContradiction q183) (Tropic.Step.cmp_link _ q22 _ _ q169 q41) (Tropic.Mag.twoMark q10 q11) :); have q188 := (fun (q43 : Tropic.Promo q10 true q3
                     (Scale.R.val t)) => have q158 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q43) q41 (Tropic.Mag.twoMark q10 q11) :);
                     have q185 := (Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.plus _ _ _ _ q158 _ q184) :); have q186 := (Tropic.Mag.plus _ _ _ _ q156 _ (Tropic.Mag.plus _ _ _ _ q142 _ q185) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q155 q59 _ q186 (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q187 :) :); have q193 := (fun
                     (q42 : ¬Tropic.Promo q10 true q3 q15) => have q189 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q42 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q188) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _
                     (@Tropic.Lin.radd q10 q26 q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ q32 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (@Tropic.Op.subRow q10 q3 _))) _ q190 :); (Tropic.Lin.finish q10 q26 true q3 true
                     (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) q191 0
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) q134 :) :); have q194 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q193) :); have q198 := (fun (q195 : Tropic.Cmp q10 q22 q3 (Scale.R.val t)) =>
                     have q196 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q10 q26 q11 _ q157 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q22 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 q195 q41
                     (Tropic.Mag.twoMark q10 q11)) _ q184)) :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q155 q59 _
                     (Tropic.Mag.plus _ _ _ _ q156 _ q196) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q197 :) :); have q199 := (Tropic.Mag.strong _ _ q11 _ _ _ q32 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q198
                     (Tropic.Step.cmp_link _ _ _ _ q34 q40) :); have q200 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q194 q41
                     (Tropic.Mag.twoMark q10 q11) :); have q201 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q26 q11 _ q60 _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ q32 q34 q40
                     (Tropic.Mag.twoMark q10 q11))) _ (Tropic.Mag.plus _ _ _ _ q199 _ q200) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl)
                     (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ q22 _ _ q194 q41) _ q201 (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q202 :) :); have q205 := (fun (q37 : Tropic.Cmp q10 q22
                     (Scale.R.val t) q3) => Tropic.Step.cmp_link _ _ _ _ q37 (Tropic.Step.cmp_link _ _ _ _ q34 q40) (Classical.byContradiction q203) :); have q206 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q205 :); have q210 := (fun (q35 : ¬Tropic.Cmp q10 q22 (Scale.R.val t) q15) => have q207 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q35 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q206 (Tropic.Pack.spot (Nat.pow 35 19)) q207 :);
                     (Tropic.Lin.finish q10 q26 false (Scale.R.val t) true (Tropic.Pack.spot (Nat.pow 35 3)) q32 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot
                     (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.spot (Nat.pow 35 19))))
                     (Tropic.Lin.plus _ _ _ _ _ q36 _ q208) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q34 q40) :) :); have q211 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210)
                     (Tropic.Step.cmp_link _ _ _ _ q34 q40) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _
                     (@Iff.refl _) this) q211 _ (@Tropic.Mag.plus q10 q26 q11 _ q60 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ q32 q34 q40
                     (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 _ _ q32 q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) (Classical.byContradiction q210) (Tropic.Step.cmp_link _ _ _ _ q34 q40)
                     (Tropic.Mag.twoMark q10 q11)))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q217 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q213 :); have q220 := (fun
                     (q214 : ¬Tropic.Cmp q10 q22 q24 q19) => have q216 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q214 :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 4))) q216 (Tropic.Pack.spot (Nat.pow 35 3)) q217 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q218) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :);
                     have q221 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) q40 :); have q223 := (fun (q33 : Tropic.Cmp q10 q22 q19 (Scale.R.val t)) => have q222 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q213 (Tropic.Step.cmp_link _ _ _ _ q33 q221) _ (@Tropic.Mag.plus q10 q26 q22 _ (@Tropic.Mag.weak q10 q26 q22 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q19 _
                     (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) (Classical.byContradiction q220) q40 (Tropic.Mag.rootMark q10 q22)) _ (@Tropic.Mag.weak q10 q26 q22 q22 q19 _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) _ _ q32 q33 q221
                     (Tropic.Mag.rootMark q10 q22))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q222 :) :); have q224 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))
                     (Tropic.Lin.ofSmall _ _ false _ true _ _ q32 q223) :); have q227 := (fun (q225 : Tropic.Cmp q10 q22 q19 q15) => have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ _ _ _ q225 q221) _ (@Tropic.Mag.plus q10 q26 q11 _ q60 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q19 _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) (Classical.byContradiction q220) q40 (Tropic.Mag.twoMark q10 q11)) _
                     (@Tropic.Mag.weak q10 q26 q11 q22 q19 _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q225 q221 (Tropic.Mag.twoMark q10 q11))))
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q226 :) :); have q228 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q227 :); have q490 := (fun
                     (q13 : ¬Tropic.Good q10 false false q6) => have q318 := (fun (q229 : Tropic.Cmp q10 q22 q19 q5) => have q230 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.ofUnit q10 q26 q70 _ (@Tropic.Mag.ofMul q10 q26 q3 _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q22 q19 q5 q229 q221))) :);
                     have q231 := (Tropic.Mag.plus _ _ _ _ q230 _ (@Tropic.Mag.plus q10 q26 q70 _ q102 _ q106) :); have q242 := (fun (q240 : Tropic.Good q10 false false q3) => Tropic.Step.cmp_link _ _ _ _ q229 q221
                     (Tropic.Step.prod_left q10 q3 q4 q5 rfl q240) :); have q244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q229 q221
                     (Tropic.Mag.twoMark q10 q70) :); have q247 := (fun (q239 : Tropic.Promo q10 true q3 q19) => have q243 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q239) q242 (Tropic.Mag.twoMark q10 q70) :); have q245 := (Tropic.Mag.plus _ _ _ _ q232 _ (Tropic.Mag.plus _ _ _ _ q243 _ q244) :);
                     have q246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73 _ (Tropic.Mag.plus _ _ _ _ q231 _ q245)
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q246 :) :); have q248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q247 :); have q249 := (Tropic.Lin.plus _ _ _ _ _
                     (Tropic.Lin.ofZero _ _ true q3 _ q238) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))) q248 :); have q255 := (fun (q252 : Tropic.Good q10 true true q3) => have q253 := (Tropic.Step.sign_zero q10 q3
                     (@Cell.height_nonneg qi1 z p w (ieval d w)) q252 :); (Tropic.Step.cmp_link _ _ _ _ q229 q221 (Tropic.Step.prod_left q10 q3 q4 q5 rfl q253) :) :); have q257 := (fun (q237 : ¬Tropic.Promo q10 true q3 q20) =>
                     have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q237 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 0))) q250 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot
                     (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q249 _ q251) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q255 :) :); have q258 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q257) :);
                     have q279 := (Tropic.Mag.plus _ _ _ _ q278 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ (@Tropic.Mag.ofMul q10 q26 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q22 q19 q5 q229 q221))) :); have q299 := (fun (q294 : ¬Tropic.Promo q10 true q3 q6) => have q295 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q295 :);
                     have q297 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ (@Tropic.Lin.rzPlus q10 q26 _ q27 _ (@Tropic.Lin.rzNeg q10 q26 _ q29))) _ q296 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot
                     (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) q297 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q255 :) :); have q300 := (Tropic.Step.promo_sign _ _ _ _
                     (Classical.byContradiction q299) :); have q307 := (fun (q234 : Tropic.Promo q10 true q3 (Scale.R.val t)) => have q261 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q234) q242 :);
                     have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q261 q93 :); have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q26 q70 _
                     (@Tropic.Mag.ofMul q10 q26 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl
                     (@Tropic.Step.cmp_link q10 q22 q19 q5 q229 q221))) _ (Tropic.Mag.plus _ _ _ _ q262 _ q102) :); have q264 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q94) _ q263 :); have q267 := (fun
                     (q260 : Tropic.Cmp q10 q22 q24 q5) => have q265 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q10 q26 q70 _ q119 _ (@Tropic.Mag.plus q10 q26 q70 _ (@Tropic.Mag.weak q10 q26 q70 q22 q3 _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q234) q242 (Tropic.Mag.twoMark q10 q70)) _ (@Tropic.Mag.weak q10 q26 q70 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q260 q40 (Tropic.Mag.twoMark q10 q70)))) :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73 _ (Tropic.Mag.plus _ _ _ _ q264 _ q265) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :);
                     have q268 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q267 :); have q272 := (fun (q259 : ¬Tropic.Cmp q10 q22 q24 q20) => have q269 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                     (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q259 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q268 (Tropic.Pack.spot (Nat.pow 35 0)) q269 :);
                     (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1)
                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q270) 0
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :); have q273 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl)
                     (Classical.byContradiction q272) q40 (Tropic.Mag.twoMark q10 q11) :); have q275 := (fun (q236 : ¬Tropic.Cmp q10 q11 q12 q20) => have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q236 (Tropic.Step.cmp_link _ q22 _ _ q258 q242) _ (Tropic.Mag.plus _ _ _ _ q60 _ q273)
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q274 :) :); have q277 := (fun (q235 : Tropic.Cmp q10 q11 q6 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20) (@Iff.refl _) (@Tropic.Op.impApp _ _
                     (@Scale.res_approx q2.G q6) q235) (Classical.byContradiction q275) :); have q280 := (Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q261 (Tropic.Mag.rootMark q10 q11)) _ q139) :); have q281 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32
                     (Tropic.Step.promo_cmp _ _ _ _ q234) q242 (Tropic.Mag.twoMark q10 q11) :); have q285 := (fun (q283 : Tropic.Cmp q10 q22 q6 (Scale.R.val t)) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q10 q26 q11 q11 q12 _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q277 q59 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q261 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ q32 q283 q13
                     (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl)) :); have q286 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q6 _ (@Tropic.Lin.rzPlus q10 q26 _ q47 _ (@Tropic.Lin.rzPlus q10 q26 _
                     (Tropic.Lin.rzNeg _ _ _ q27) _ q29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q285) :); have q290 := (fun (q287 : Tropic.Promo q10 true q6 q15) =>
                     have q288 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q287) q13 :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q288 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.strong q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q277 q59) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl)
                     (Tropic.Step.promo_cmp _ _ _ _ q287) q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q289 :) :); have q291 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q290 :); have q302 := (fun (q282 : ¬Tropic.Cmp q10 q22 q6 q5) => have q292 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q282 :);
                     have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q291 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q292 :); (Tropic.Lin.finish q10 q26 true q6 true (Tropic.Pack.spot
                     (Nat.pow 35 8)) (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Lin.plus _ _ _ _ _ q286 _ q293) 0
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) q300 :) :); have q303 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl)
                     (Classical.byContradiction q302) q13 (Tropic.Mag.twoMark q10 q11) :); have q304 := (Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.plus _ _ _ _ q281 _ q303) :); have q305 := (Tropic.Mag.plus _ _ _ _ q280 _
                     (Tropic.Mag.plus _ _ _ _ q142 _ q304) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q277 q59 _ q305
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q306 :) :); have q312 := (fun (q233 : ¬Tropic.Promo q10 true q3 q15) => have q308 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q233 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q307) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 19))) q308 :); have q310 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ q47) _ q309 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6))
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) q310 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q255 :) :);
                     have q313 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q312) :); have q314 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q313 q242 (Tropic.Mag.twoMark q10 q70) :); have q315 := (Tropic.Mag.plus _ _ _ _ q314 _ (@Tropic.Mag.plus q10 q26 q70 _ (@Tropic.Mag.strong q10 q26 q70 q22 q15 _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q19 _ (Tropic.spot_intro q10 q26 4 q19 35 rfl rfl) q227 (@Tropic.Step.cmp_link q10 q22 q3 q15 q313 q242)) _ q244) :); have q316 := (Tropic.Mag.plus _ _ _ _ q231 _
                     (Tropic.Mag.plus _ _ _ _ q232 _ q315) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73 _ q316
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q317 :) :); have q319 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q318 :); have q324 := (fun
                     (q21 : ¬Tropic.Cmp q10 q22 q19 q20) => have q320 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q21 :); have q321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 7))) q319 (Tropic.Pack.spot (Nat.pow 35 0)) q320 :); have q322 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q228 _ q321 :);
                     (Tropic.Lin.finish q10 q26 false q19 true (Tropic.Pack.spot (Nat.pow 35 4)) (@Tropic.spot_intro q10 _ 4 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))
                     (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q224 _ q322) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q221 :) :); have q325 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q324) q221 :);
                     have q403 := (fun (q333 : Tropic.Cmp q10 q22 q24 q5) => have q342 := (fun (q340 : Tropic.Good q10 false false q3) => Tropic.Step.cmp_link _ _ _ _ q333 q40 (Tropic.Step.prod_left q10 q3 q4 q5 rfl q340) :);
                     have q360 := (Tropic.Mag.plus _ _ _ _ q278 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ (@Tropic.Mag.ofMul q10 q26 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q22 q24 q5 q333 q40))) :); have q382 := (fun (q379 : Tropic.Good q10 true true q3) => have q380 := (Tropic.Step.sign_zero q10 q3
                     (@Cell.height_nonneg qi1 z p w (ieval d w)) q379 :); (Tropic.Step.cmp_link _ _ _ _ q333 q40 (Tropic.Step.prod_left q10 q3 q4 q5 rfl q380) :) :); have q384 := (fun (q375 : ¬Tropic.Promo q10 true q3 q6) =>
                     have q376 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q375 :); have q377 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 8))) q376 :); have q378 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ (@Tropic.Lin.rzPlus q10 q26 _ q27 _ (@Tropic.Lin.rzNeg q10 q26 _ q29))) _ q377 :);
                     (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7)))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) q378 0
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) q382 :) :); have q385 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q384) :); have q392 := (fun (q335 : Tropic.Promo q10 true q3 (Scale.R.val t)) =>
                     have q343 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q335) q342 :); have q344 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl)
                     (@Scale.R.mod q2.G t) q343 q93 :); have q345 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q26 q70 _ (@Tropic.Mag.ofMul q10 q26 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _
                     (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q22 q24 q5 q333 q40))) _ (Tropic.Mag.plus _ _ _ _ q344 _ q102) :);
                     have q346 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q94) _ q345 :); have q349 := (fun (q339 : Tropic.Cmp q10 q22 q24 q5) => have q347 := (Tropic.Mag.plus _ _ _ _ q107 _
                     (@Tropic.Mag.plus q10 q26 q70 _ q119 _ (@Tropic.Mag.plus q10 q26 q70 _ (@Tropic.Mag.weak q10 q26 q70 q22 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q335) q342
                     (Tropic.Mag.twoMark q10 q70)) _ (@Tropic.Mag.weak q10 q26 q70 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q339 q40 (Tropic.Mag.twoMark q10 q70)))) :);
                     have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73 _ (Tropic.Mag.plus _ _ _ _ q346 _ q347)
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q348 :) :); have q350 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q349 :); have q354 := (fun
                     (q338 : ¬Tropic.Cmp q10 q22 q24 q20) => have q351 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q338 :); have q352 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 7))) q350 (Tropic.Pack.spot (Nat.pow 35 0)) q351 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus
                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q352) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :); have q355 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) (Classical.byContradiction q354) q40 (Tropic.Mag.twoMark q10 q11) :); have q357 := (fun
                     (q337 : ¬Tropic.Cmp q10 q11 q12 q20) => have q356 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q337 q325 _
                     (Tropic.Mag.plus _ _ _ _ q60 _ q355) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q356 :) :); have q359 := (fun (q336 : Tropic.Cmp q10 q11 q6 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20)
                     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q6) q336) (Classical.byContradiction q357) :); have q361 := (Tropic.Mag.plus _ _ _ _ q360 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q343 (Tropic.Mag.rootMark q10 q11)) _ q139) :); have q362 := (Tropic.Mag.weak _ _ _ q22 _ _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q335) q342 (Tropic.Mag.twoMark q10 q11) :); have q366 := (fun (q364 : Tropic.Cmp q10 q22 q6 (Scale.R.val t)) => Tropic.Mag.finish _ _
                     (@Tropic.Mag.forceOut q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q359 q59 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q343 (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ q32 q364 q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl)) :); have q367 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q6 _
                     (@Tropic.Lin.rzPlus q10 q26 _ q47 _ (@Tropic.Lin.rzPlus q10 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q366) :);
                     have q371 := (fun (q368 : Tropic.Promo q10 true q6 q15) => have q369 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q368) q13 :); have q370 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q369 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.strong q10 q26 q11 q11 q12 _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q359 q59) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q15 _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q368) q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q370 :) :);
                     have q372 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q371 :); have q387 := (fun (q363 : ¬Tropic.Cmp q10 q22 q6 q5) => have q373 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q363 :); have q374 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q372 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q373 :);
                     (Tropic.Lin.finish q10 q26 true q6 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
                     (Tropic.Lin.plus _ _ _ _ _ q367 _ q374) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q385 :) :); have q388 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) (Classical.byContradiction q387) q13 (Tropic.Mag.twoMark q10 q11) :); have q389 := (Tropic.Mag.plus _ _ _ _ q157 _ (Tropic.Mag.plus _ _ _ _ q362 _ q388) :);
                     have q390 := (Tropic.Mag.plus _ _ _ _ q361 _ (Tropic.Mag.plus _ _ _ _ q142 _ q389) :); have q391 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q359 q59 _ q390 (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q391 :) :); have q397 := (fun (q334 : ¬Tropic.Promo q10 true q3 q15) =>
                     have q393 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q334 :); have q394 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))
                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q392) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q393 :); have q395 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ q47) _ q394 :);
                     (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19))
                     (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 19))))) q395 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q382 :) :); have q398 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q397) :); have q399 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.ofUnit q10 q26 q11 _ (@Tropic.Mag.ofMul q10 q26 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q4 _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl
                     (@Tropic.Step.cmp_link q10 q22 q24 q5 q333 q40))) _ q139 :); have q400 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q26 q11 _ q278 _ q60) _ q399 :); have q401 := (Tropic.Mag.plus _ _ _ _ q142 _
                     (@Tropic.Mag.plus q10 q26 q11 _ q157 _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q22 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q398 q342
                     (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q333 q40 (Tropic.Mag.twoMark q10 q11)))) :);
                     have q402 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (Tropic.Step.cmp_link _ q22 _ _ q398 q342) _
                     (Tropic.Mag.plus _ _ _ _ q400 _ q401) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q402 :) :); have q404 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q403 :); have q408 := (fun (q332 : ¬Tropic.Cmp q10 q22 q24 q20) => have q405 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q332 :);
                     have q406 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q404 (Tropic.Pack.spot (Nat.pow 35 0)) q405 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2))
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
                     (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q406) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :);
                     have q409 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) (Classical.byContradiction q408) q40 (Tropic.Mag.twoMark q10 q11) :);
                     have q411 := (fun (q331 : ¬Tropic.Cmp q10 q11 q12 q20) => have q410 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q331 q325 _
                     (Tropic.Mag.plus _ _ _ _ q60 _ q409) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q410 :) :); have q413 := (fun (q330 : Tropic.Cmp q10 q11 q6 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20)
                     (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q6) q330) (Classical.byContradiction q411) :); have q415 := (fun (q329 : Tropic.Cmp q10 q22 q6 (Scale.R.val t)) =>
                     have q414 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q413 q59 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) (@Tropic.Step.cmp_link q10 q22 q6 _ q329 q13) (Tropic.Mag.rootMark q10 q11)) _
                     (@Tropic.Mag.weak q10 q26 q11 q22 q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ q32 q329 q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q414 :) :);
                     have q416 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q6 _ (@Tropic.Lin.rzPlus q10 q26 _ q47 _ (@Tropic.Lin.rzPlus q10 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q29))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q32 q415) :); have q419 := (fun (q417 : Tropic.Cmp q10 q22 q6 q15) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q10 q26 q11 q11 q15 _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) (@Tropic.Step.cmp_link q10 q22 q6 q15 q417 q13) _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.strong q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q413 q59) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q417 q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl)) :);
                     have q420 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q419 :); have q424 := (fun (q328 : ¬Tropic.Cmp q10 q22 q6 q5) => have q421 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q328 :); have q422 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q420 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q421 :);
                     (Tropic.Lin.finish q10 q26 false q6 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))))
                     (Tropic.Lin.plus _ _ _ _ _ q416 _ q422) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q13 :) :); have q425 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q424) q13 :); have q426 := (Tropic.Mag.ofMul _ _ _ _
                     (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 13 q4 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) rfl q425 :); have q429 := (fun (q427 : Tropic.Good q10 false false q3) =>
                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q424) q13 (Tropic.Step.prod_left q10 q3 q4 q5 rfl q427) :); have q432 := (Tropic.Mag.ofUnit _ _ q70 _ q426 :); have q468 := (fun
                     (q465 : Tropic.Good q10 true true q3) => have q466 := (Tropic.Step.sign_zero q10 q3 (@Cell.height_nonneg qi1 z p w (ieval d w)) q465 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q424) q13
                     (Tropic.Step.prod_left q10 q3 q4 q5 rfl q466) :) :); have q470 := (fun (q461 : ¬Tropic.Promo q10 true q3 q6) => have q462 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q461 :);
                     have q463 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q462 :); have q464 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _
                     (@Tropic.Lin.rzPlus q10 q26 _ q27 _ (@Tropic.Lin.rzNeg q10 q26 _ q29))) _ q463 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8))))) q464 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q468 :) :); have q471 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q470) :); have q478 := (fun
                     (q16 : Tropic.Promo q10 true q3 (Scale.R.val t)) => have q430 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q16) q429 :); have q431 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q430 q93 :); have q433 := (Tropic.Mag.plus _ _ _ _ q431 _ q102 :); have q434 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q94) _
                     (Tropic.Mag.plus _ _ _ _ q432 _ q433) :); have q437 := (fun (q327 : Tropic.Cmp q10 q22 q24 q5) => have q435 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q10 q26 q70 _ q119 _ (@Tropic.Mag.plus q10 q26 q70 _
                     (@Tropic.Mag.weak q10 q26 q70 q22 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q16) q429 (Tropic.Mag.twoMark q10 q70)) _ (@Tropic.Mag.weak q10 q26 q70 q22 q24 _
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q327 q40 (Tropic.Mag.twoMark q10 q70)))) :); have q436 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (@Tropic.spot_intro q10 q26 11 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 12 q25 35 rfl rfl) q100 q73 _ (Tropic.Mag.plus _ _ _ _ q434 _ q435) (@Tropic.checked q10 q26 _ 35 rfl rfl) :);
                     (Tropic.Mag.finish _ _ q436 :) :); have q438 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q437 :); have q442 := (fun (q326 : ¬Tropic.Cmp q10 q22 q24 q20) =>
                     have q439 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q326 :); have q440 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q438
                     (Tropic.Pack.spot (Nat.pow 35 0)) q439 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                     (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot
                     (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0))))
                     (Tropic.Lin.plus _ _ _ _ _ q65 _ q440) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :); have q443 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) (Classical.byContradiction q442) q40 (Tropic.Mag.twoMark q10 q11) :); have q445 := (fun (q18 : ¬Tropic.Cmp q10 q11 q12 q20) => have q444 := (Tropic.Mag.forceOut _ _ _ _ _ _
                     (@Tropic.spot_intro q10 _ 0 q20 35 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 1 q12 35 rfl rfl) q18 q325 _ (Tropic.Mag.plus _ _ _ _ q60 _ q443) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q444 :) :);
                     have q447 := (fun (q17 : Tropic.Cmp q10 q11 q6 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q6) q17) (Classical.byContradiction q445) :);
                     have q448 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) _ _ q32 (Tropic.Step.promo_cmp _ _ _ _ q16) q429 (Tropic.Mag.twoMark q10 q11) :); have q452 := (fun (q450 : Tropic.Cmp q10 q22 q6
                     (Scale.R.val t)) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q447 q59 _
                     (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q430 (Tropic.Mag.rootMark q10 q11)) _
                     (@Tropic.Mag.weak q10 q26 q11 q22 q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ q32 q450 q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl)) :); have q453 := (Tropic.Lin.plus _ _ _ _ _
                     (@Tropic.Lin.ofZero q10 q26 _ q6 _ (@Tropic.Lin.rzPlus q10 q26 _ q47 _ (@Tropic.Lin.rzPlus q10 q26 _ (Tropic.Lin.rzNeg _ _ _ q27) _ q29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))
                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q32 q452) :); have q457 := (fun (q454 : Tropic.Promo q10 true q6 q15) => have q455 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q454) q13 :);
                     have q456 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) this) q455 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.strong q10 q26 q11 q11 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q447 q59) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q454) q13 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :);
                     (Tropic.Mag.finish _ _ q456 :) :); have q458 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q457 :); have q473 := (fun (q449 : ¬Tropic.Cmp q10 q22 q6 q5) =>
                     have q459 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q449 :); have q460 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))) q458
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q459 :); (Tropic.Lin.finish q10 q26 true q6 true (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Lin.plus _ _ _ _ _ q453 _ q460) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q471 :) :); have q474 := (Tropic.Mag.weak _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) _ _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) (Classical.byContradiction q473) q13 (Tropic.Mag.twoMark q10 q11) :); have q475 := (Tropic.Mag.plus _ _ _ _ q157 _
                     (Tropic.Mag.plus _ _ _ _ q448 _ q474) :); have q476 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.plus q10 q26 q11 _ q278 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q426)) _
                     (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.weak q10 q26 q11 q11 _ _ q32 q12 _ (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) (@Scale.R.mod q2.G t) q430 (Tropic.Mag.rootMark q10 q11)) _ q139)) _
                     (Tropic.Mag.plus _ _ _ _ q142 _ q475) :); have q477 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 35 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 8 q6 35 rfl rfl) q447 q59 _ q476
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q477 :) :); have q483 := (fun (q14 : ¬Tropic.Promo q10 true q3 q15) => have q479 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                     (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q14 :); have q480 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q478) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 19))) q479 :); have q481 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 _ _ q3 _ (@Tropic.Lin.radd q10 _ q15 _ (@Tropic.spot_intro q10 _ 19 q15 35 rfl rfl) _ _
                     (@Tropic.spot_intro q10 _ 3 _ 35 rfl rfl) q3 _ (@Tropic.spot_intro q10 _ 6 q3 35 rfl rfl) (@Tropic.Op.subRow q10 q3 _))) _ q480 :); (Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6))
                     (@Tropic.spot_intro q10 _ 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) q481 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q468 :) :);
                     have q484 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q483) :); have q485 := (Tropic.Mag.plus _ _ _ _ q142 _ (@Tropic.Mag.plus q10 q26 q11 _ q157 _ (@Tropic.Mag.plus q10 q26 q11 _
                     (@Tropic.Mag.weak q10 q26 q11 q22 q3 _ (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) q15 _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) q484 q429 (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q26 q11 q22 q6 _
                     (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) (Classical.byContradiction q424) q13 (Tropic.Mag.twoMark q10 q11)))) :); have q486 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.plus q10 q26 q11 _ q278 _ (@Tropic.Mag.ofUnit q10 q26 q11 _ q426)) _ (@Tropic.Mag.plus q10 q26 q11 _ (@Tropic.Mag.strong q10 q26 q11 q11 q12 _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q6 _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q413 q59) _ q139)) _ q485 :); have q489 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q26 19 q15 35 rfl rfl) _ _
                     (Tropic.spot_intro q10 q26 1 q12 35 rfl rfl) q487 (Tropic.Step.cmp_link _ q22 _ _ q484 q429) _ q486 q488 :); (Tropic.Mag.finish _ _ q489 :) :); have q492 := (fun (q8 : ¬Tropic.Cmp q10 q11 q6 q12) =>
                     Tropic.Step.cmp_z _ _ _ _ q8 (Classical.byContradiction q490) :); have q493 := (Tropic.Op.impApp _ _ (@Scale.res_approx q2.G q6) (Classical.byContradiction q492) :); have q494 := (@Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q20)
                     (@Iff.refl _) q493 :); have q499 := (Tropic.Step.of_zero q10 q6 true (Classical.byContradiction q490) :); have q500 := (fun (q498 : Tropic.Promo q10 true q3 q6) => Tropic.Step.promo_sign _ _ _ _ q498 q499 :);
                     have q501 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q26 8 q6 35 rfl rfl) q500 :); have q502 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q163 (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 35 8))) q501 :); have q503 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q26 _ q3 _ (@Tropic.Lin.rzPlus q10 q26 _ q27 _ (@Tropic.Lin.rzNeg q10 q26 _ q29))) _ q502 :); have q505 := (fun
                     (q497 : ¬Tropic.Good q10 true true q3) => Tropic.Lin.finish q10 q26 true q3 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q10 q26 6 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 6)) 1))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5))
                     (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) q503 0
                     (@Tropic.checked q10 q26 _ 35 rfl rfl) q497 :); have q506 := (Tropic.Step.prod_sign q10 q3 q4 q5 rfl true false (Classical.byContradiction q505) (Classical.byContradiction q130) :); have q508 := (fun
                     (q496 : Tropic.Cmp q10 q22 q24 q5) => Tropic.Step.cmp_link _ _ _ _ q496 q40 (Tropic.Step.sign_zero _ _ q131 q506) :); have q509 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                     (Tropic.spot_intro q10 q26 7 q5 35 rfl rfl) q508 :); have q513 := (fun (q495 : ¬Tropic.Cmp q10 q22 q24 q20) => have q510 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) q495 :);
                     have q511 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) q509 (Tropic.Pack.spot (Nat.pow 35 0)) q510 :); (Tropic.Lin.finish q10 q26 false q24 true (Tropic.Pack.spot (Nat.pow 35 2))
                     (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
                     (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 35 6)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))) (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q511) 0 (@Tropic.checked q10 q26 _ 35 rfl rfl) q40 :) :);
                     have q514 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q513) q40 :); have q515 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 35 rfl rfl) _ _
                     (@Tropic.spot_intro _ _ 1 _ 35 rfl rfl) q494 q514 _ (@Tropic.Mag.plus q10 q26 q11 _ q60 _ (@Tropic.Mag.weak q10 q26 q11 q22 q24 _ (Tropic.spot_intro q10 q26 2 q24 35 rfl rfl) q20 _
                     (Tropic.spot_intro q10 q26 0 q20 35 rfl rfl) (Classical.byContradiction q513) q40 (Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q26 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q515 :)
                   exact Classical.byContradiction q516)
  rw [mul_right_comm _ (1+_) _, mul_assoc _ (1+_) _, ← c.frequencies.2.2,
    ← div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                       let q4 := Tropic.Step.one q3
                       have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                         Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0 (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                       have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                         Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1 (Cell.lo c) 11 rfl rfl
                       have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                         Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 2 q4 11 rfl rfl
                       have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                       have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                       have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                       have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                         Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                       have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4 (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                       have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3 (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                       have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                         Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                       have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                         (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                       have q21 := fun (q1 : ¬0 < Cell.freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Cell.freq c)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                         (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q14 :);
                         (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                            Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                       exact Classical.byContradiction q21)), ← div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Hy ℝ) := hnatCast z.n
                                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                 have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4
                                                                                   (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                                                                 exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5)))]
  exact l c

end Params

section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A} {I : Type}
open Classical in
def prune (f : A.Chip → Prop) : A.Rod I I :=
  fun c => if f c then .id else 0

lemma prune_on {f : A.Chip → Prop} {c : A.Chip} (h : f c) (x : c.Vec I) :
    Rod.hit (prune f) x = x := by simp [Rod.hit,prune,h]

lemma prune_off {f : A.Chip → Prop} {c : A.Chip} (h : ¬ f c) (x : c.Vec I) :
    Rod.hit (prune f) x = 0 := by simp [Rod.hit,prune,h]

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def prune (f : z.Flag p) : z.Pen p := Transfer.Prog.read ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop)) (fun ρ => Atlas.Rod ((delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)) (fun ρ => Atlas.prune (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Chip
  ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
  (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (delta% z.toSettings.12)) f) (rods z p z.L z.L) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q4 := fixed StationField
                                           let q32 := z.L
                                           have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                             StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q52 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q50 := (fun (q7 : ShelfModel.Sample → ℕ)
                                             (q8 : Rep q1 z.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q11 q8 :); have q48 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) =>
                                             have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q47 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9
                                             (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                             (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q18 (Rep.reidx q6 q15) :); have q20 := (Transfer.Prog.models_push _
                                             (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run i)) q19 (Rep.reidx q8 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run i)) q20
                                             (Rep.reidx q10 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :);
                                             have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _
                                             (fun i => Atlas.Chip (q16 i (q5 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                             (fun i => Prop) q24 (@Transfer.tr_std q15.stage Type Prop) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q46 := (fun (q27 : Reidx q15.stage)
                                             (q28 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q27.run i) (q5 (q15.run (q27.run i)))) → Prop) (q29 : Rep q27.stage f q28) => have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                             StationField) q4 _ z.k _ (fun i => q2 (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q15) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q6 q15) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
                                             (q15.run (q27.run i))) q34 (Rep.reidx (Rep.reidx q8 q15) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q27.run i))) q35 (Rep.reidx
                                             (Rep.reidx q10 q15) q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q27.run i)) q36
                                             (@Rep.reidx _ _ _ _ q16 q17 q27) :); have q44 := (fun (q30 : ShelfModel.Sample → Type) (q31 : Rep q27.stage q32 q30) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ z.L _ q30 q37 q31 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ q28 q38 q29 :);
                                             have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q32 _ q30 q37 q31 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ q32 _ q30 q40 q31 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q41 :);
                                             have q43 := (@Transfer.Prog.fits q27.stage
                                             ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop))
                                             (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.prune ρ.2) (Transfer.Prog.push
                                             ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)
                                             (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
                                             (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z)
                                             (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ)
                                             (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar)
                                             (maps z)) q32) f) (rods z p q32 q32) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q27.run i))⟩, q5 (q15.run (q27.run i))⟩, q7 (q15.run (q27.run i))⟩, q9 (q15.run (q27.run i))⟩, q16
                                             (q27.run i)⟩, q30 i⟩, q28 i⟩) q39 q42 :); (Transfer.doneBase q27.stage _ q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage (Type 1) Type) q44 :) :);
                                             (Transfer.discharge _ _ (Flag z p) _ _ q26 q46 :) :); (Transfer.discharge _ _ (atlases z) _ _ q14 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q48 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q52 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q54 :)
                                           exact Transfer.doneClose _ _ q56))

variable {c : z.Cell p} {f : z.Flag p}

lemma prune_on (h : c ∈ f) (x : z.yarn c) : (z.prune f).hit x = x := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f : Atlas.Chip (capture_3 p) → Prop} {c : Atlas.Chip (capture_3 p)}, f c → ∀ (capture_4 : Type) (x : Atlas.Chip.Vec c capture_4), Atlas.Rod.hit
     (Atlas.prune f) x = x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q26 := GermKit.U.standard Type
      let q27 := chip z p
      let q60 := z.L
      have q76 := @Rod.hit._proof_1 qi1 z p q60 q60 c (prune z f) x
      let q122 := rods z p q60 q60
      have q139 := fun (q85 : ShelfModel.Stage) => have q137 := (fun (q86 : ShelfModel.Sample → StationField) (q87 : Rep q85 z.k q86) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q86
        (@Transfer.Prog.models_empty q85) q87 :); have q135 := (fun (q88 : ShelfModel.Sample → Nat.Primes) (q89 : Rep q85 p q88) => have q133 := (fun (q90 : ShelfModel.Sample → ℕ) (q91 : Rep q85 z.n q90) =>
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q90 q94 q91 :); have q131 := (fun (q92 : ShelfModel.Sample → ℝ) (q93 : Rep q85 z.bar q92) => have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q92 q95 q93 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q96 :); have q130 := (fun (q98 : Reidx q85)
        (q99 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q86 (q98.run i)) p (q90 (q98.run i)) (q92 (q98.run i))) (q100 : Rep q98.stage q19 q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q86 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q87 q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q88 (q98.run i)) q101
        (Rep.reidx q89 q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q90 (q98.run i)) q102 (Rep.reidx q91 q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
        q92 (q98.run i)) q103 (Rep.reidx q93 q98) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q99 q104 q100 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q99 i (q88 (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q106 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q107 (@Transfer.tr_std q98.stage Type Prop) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :);
        have q129 := (fun (q110 : Reidx q98.stage) (q111 : (i : ShelfModel.Sample) → Atlas.Chip (q99 (q110.run i) (q88 (q98.run (q110.run i)))) → Prop) (q112 : Rep q110.stage f q111) => have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q86 (q98.run (q110.run i))) (@Transfer.Prog.models_empty q110.stage) (Rep.reidx (Rep.reidx q87 q98) q110) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q88 (q98.run (q110.run i))) q115 (Rep.reidx (Rep.reidx q89 q98) q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q90 (q98.run (q110.run i))) q116
        (Rep.reidx (Rep.reidx q91 q98) q110) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q92 (q98.run (q110.run i))) q117 (Rep.reidx (Rep.reidx q93 q98) q110) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q99 (q110.run i)) q118 (@Rep.reidx _ q18 _ q19 q99 q100 q110) :); have q127 := (fun
        (q113 : ShelfModel.Sample → Type) (q114 : Rep q110.stage q60 q113) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ z.L _ q113 q119 q114 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ q111 q120 q112 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ q113 q119 q114 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q60 _ q113 q123 q114 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q124 :); have q126 := (@Transfer.Prog.fits q110.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.prune ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q26
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q60) f) q122 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q86 (q98.run (q110.run i))⟩, q88
        (q98.run (q110.run i))⟩, q90 (q98.run (q110.run i))⟩, q92 (q98.run (q110.run i))⟩, q99 (q110.run i)⟩, q113 i⟩, q111 i⟩) q121 q125 :); (Transfer.doneBase q110.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q110.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q109 q129 :) :); (Transfer.discharge _ _ q18 _ _ q97 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85 Type ℝ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type ℕ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type Nat.Primes) q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) StationField) q137 :)
      have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q163 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q161 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q159 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q158 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q28
        (@Transfer.tr_std q15.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q157 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run i) (q4
        (q15.run (q31.run i)))) → Prop) (q33 : Rep q31.stage f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx (Rep.reidx q3 q15) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q31) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8
        (q15.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q37
        (@Rep.reidx _ q18 _ q19 q16 q17 q31) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q156 := (fun (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run
        (q40.run i)) (q4 (q15.run (q31.run (q40.run i)))))) (q42 : Rep q40.stage c q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run i))))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run i)))) q43 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q15) q31) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q40) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run i))) q46 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run (q40.run i)) (q4 (q15.run (q31.run (q40.run i))))))
        (@Transfer.Prog.models_empty q40.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q49 (@Transfer.tr_std q40.stage Type Prop) :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed Prop)) _ f _ (fun i => q32 (q40.run i)) q50 (@Rep.reidx _ _ _ f q32 q33 q40) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ c _ q41 q51 q42 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed Prop) f c) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q32 (q40.run i) (q41 i))
        (@Transfer.Prog.models_empty q40.stage) q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q54 :); have q155 := (fun (q56 : Reidx q40.stage) (q57 : ∀ (i : ShelfModel.Sample), q32 (q40.run (q56.run i)) (q41
        (q56.run i))) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q40) q56 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q31) q40) q56 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q31) q40) q56 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run (q56.run i)))))
        (@Transfer.Prog.models_empty q56.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run (q56.run i))))) q64 q62 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run (q56.run i))))) q65 q61 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q40) q56 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run (q56.run i))))) q66 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run (q56.run i)))) q68 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) q56) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q27 _ c _ (fun i => q41 (q56.run i)) q69 (@Rep.reidx _ q27 _ c q41 q42 q56) :); have q153 := (fun (q58 : ShelfModel.Sample → Type)
        (q59 : Rep q56.stage q60 q58) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ q58 q70 q59 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q71 :); have q152 := (fun
        (q73 : Reidx q56.stage) (q74 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q41 (q56.run (q73.run i))) (q58 (q73.run i))) (q75 : Rep q73.stage x q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ _ _ _ _ q63 q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) q77 (Rep.reidx q62 q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run
        (q56.run (q73.run i)))))) q78 (Rep.reidx q61 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) q79 (@Rep.reidx _ q10 _ _ _ q67 q73) :);
        have q81 := (Rep.reidx (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) q56) q73 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run (q56.run (q73.run i))))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ (fun i => q58 (q73.run i)) q82
        (Rep.reidx q59 q73) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ (fun i => q58 (q73.run i)) q83 (Rep.reidx q59 q73) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ z.L _ (fun i => q58
        (q73.run i)) q82 (Rep.reidx q59 q73) :); have q141 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q32 q33 q40) q56) q73 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)
        (Flag z p) _ f _ (fun i => q32 (q40.run (q56.run (q73.run i)))) q140 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q142 :); have q144 := (@Transfer.Prog.models_push q73.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q122
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) q26 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q26 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q60) q60) (prune z f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q4 (q15.run (q31.run (q40.run (q56.run
        (q73.run i)))))⟩, q6 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q8 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q16 (q31.run (q40.run (q56.run (q73.run i))))⟩, q58 (q73.run i)⟩, q58 (q73.run i)⟩) (fun i =>
        Atlas.prune (q32 (q40.run (q56.run (q73.run i))))) q84 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q27 _ c _ (fun i => q41 (q56.run (q73.run i))) q144 (@Rep.reidx _ q27 _ c _
        (@Rep.reidx _ q27 _ c q41 q42 q56) q73) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec z c q60) _ x _ q74 q145 q75 :); have q147 := (Transfer.tr_eq _ _ (Rod.hit (prune z f) x) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q146) q75 :); have q150 := (fun (q148 : ShelfModel.Sample) => q0 _ _ _ _ (q57 (q73.run q148)) (q58 (q73.run q148)) (q74 q148) :); (Transfer.doneBase q73.stage _
        (Transfer.finish _ _ q147 q150) :) :); (Transfer.discharge _ _ (yarn z c) _ _ q72 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage (Type 1) Type) q153 :) :);
        (Transfer.dischargeProof _ _ _ h _ q55 q155 :) :); (Transfer.discharge _ _ q27 _ _ q39 q156 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q30 q157 :) :); (Transfer.discharge _ _ q18 _ _ q14 q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q165 :)
      exact Transfer.doneClose _ _ q167); clear p c f prune_on h x; intro capture p capture capture capture f c h capture x); exact Atlas.prune_on h x

lemma prune_off (h : ¬ c ∈ f) (x : z.yarn c) : (z.prune f).hit x = 0 := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f : Atlas.Chip (capture_3 p) → Prop} {c : Atlas.Chip (capture_3 p)}, ¬f c → ∀ (capture_4 : Type) (x : Atlas.Chip.Vec c capture_4), Atlas.Rod.hit
     (Atlas.prune f) x = Atlas.vecZero from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q26 := GermKit.U.standard Type
      let q27 := chip z p
      let q60 := z.L
      have q76 := @Rod.hit._proof_1 qi1 z p q60 q60 c (prune z f) x
      let q122 := rods z p q60 q60
      have q139 := fun (q85 : ShelfModel.Stage) => have q137 := (fun (q86 : ShelfModel.Sample → StationField) (q87 : Rep q85 z.k q86) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q86
        (@Transfer.Prog.models_empty q85) q87 :); have q135 := (fun (q88 : ShelfModel.Sample → Nat.Primes) (q89 : Rep q85 p q88) => have q133 := (fun (q90 : ShelfModel.Sample → ℕ) (q91 : Rep q85 z.n q90) =>
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q90 q94 q91 :); have q131 := (fun (q92 : ShelfModel.Sample → ℝ) (q93 : Rep q85 z.bar q92) => have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q92 q95 q93 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q96 :); have q130 := (fun (q98 : Reidx q85)
        (q99 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q86 (q98.run i)) p (q90 (q98.run i)) (q92 (q98.run i))) (q100 : Rep q98.stage q19 q99) => have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q86 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q87 q98) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q88 (q98.run i)) q101
        (Rep.reidx q89 q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q90 (q98.run i)) q102 (Rep.reidx q91 q98) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
        q92 (q98.run i)) q103 (Rep.reidx q93 q98) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q99 q104 q100 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q99 i (q88 (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q106 :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q107 (@Transfer.tr_std q98.stage Type Prop) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q108 :);
        have q129 := (fun (q110 : Reidx q98.stage) (q111 : (i : ShelfModel.Sample) → Atlas.Chip (q99 (q110.run i) (q88 (q98.run (q110.run i)))) → Prop) (q112 : Rep q110.stage f q111) => have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q86 (q98.run (q110.run i))) (@Transfer.Prog.models_empty q110.stage) (Rep.reidx (Rep.reidx q87 q98) q110) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q88 (q98.run (q110.run i))) q115 (Rep.reidx (Rep.reidx q89 q98) q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q90 (q98.run (q110.run i))) q116
        (Rep.reidx (Rep.reidx q91 q98) q110) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q92 (q98.run (q110.run i))) q117 (Rep.reidx (Rep.reidx q93 q98) q110) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q99 (q110.run i)) q118 (@Rep.reidx _ q18 _ q19 q99 q100 q110) :); have q127 := (fun
        (q113 : ShelfModel.Sample → Type) (q114 : Rep q110.stage q60 q113) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ z.L _ q113 q119 q114 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ q111 q120 q112 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ q113 q119 q114 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q60 _ q113 q123 q114 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q124 :); have q126 := (@Transfer.Prog.fits q110.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.prune ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q26
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q60) f) q122 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q86 (q98.run (q110.run i))⟩, q88
        (q98.run (q110.run i))⟩, q90 (q98.run (q110.run i))⟩, q92 (q98.run (q110.run i))⟩, q99 (q110.run i)⟩, q113 i⟩, q111 i⟩) q121 q125 :); (Transfer.doneBase q110.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q110.stage (Type 1) Type) q127 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q109 q129 :) :); (Transfer.discharge _ _ q18 _ _ q97 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85 Type ℝ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type ℕ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 Type Nat.Primes) q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85 (Type 1) StationField) q137 :)
      have q169 := fun (q1 : ShelfModel.Stage) => have q167 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q165 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q163 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q161 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q160 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q28
        (@Transfer.tr_std q15.stage Type Prop) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q159 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run i) (q4
        (q15.run (q31.run i)))) → Prop) (q33 : Rep q31.stage f q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage)
        (Rep.reidx (Rep.reidx q3 q15) q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q31) :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8
        (q15.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q37
        (@Rep.reidx _ q18 _ q19 q16 q17 q31) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q158 := (fun (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run
        (q40.run i)) (q4 (q15.run (q31.run (q40.run i)))))) (q42 : Rep q40.stage c q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run i))))
        (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run i)))) q43 (Rep.reidx
        (Rep.reidx (Rep.reidx q5 q15) q31) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q40) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run i))) q46 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run (q40.run i)) (q4 (q15.run (q31.run (q40.run i))))))
        (@Transfer.Prog.models_empty q40.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Prop) _ (fun i => Prop) q49 (@Transfer.tr_std q40.stage Type Prop) :); have q51 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed Prop)) _ f _ (fun i => q32 (q40.run i)) q50 (@Rep.reidx _ _ _ f q32 q33 q40) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ c _ q41 q51 q42 :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed Prop) f c) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q32 (q40.run i) (q41 i))
        (@Transfer.Prog.models_empty q40.stage) q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q54 :); have q156 := (fun (q56 : Reidx q40.stage) (q57 : ∀ (i : ShelfModel.Sample), ¬q32 (q40.run (q56.run i)) (q41
        (q56.run i))) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q40) q56 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q31) q40) q56 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q31) q40) q56 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run (q56.run i)))))
        (@Transfer.Prog.models_empty q56.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run (q56.run i))))) q64 q62 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run (q56.run i))))) q65 q61 :); have q67 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q40) q56 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run (q56.run i))))) q66 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run (q56.run i)))) q68 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) q56) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q27 _ c _ (fun i => q41 (q56.run i)) q69 (@Rep.reidx _ q27 _ c q41 q42 q56) :); have q154 := (fun (q58 : ShelfModel.Sample → Type)
        (q59 : Rep q56.stage q60 q58) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ q58 q70 q59 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q71 :); have q153 := (fun
        (q73 : Reidx q56.stage) (q74 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q41 (q56.run (q73.run i))) (q58 (q73.run i))) (q75 : Rep q73.stage x q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ _ _ _ _ q63 q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) q77 (Rep.reidx q62 q73) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q40.run
        (q56.run (q73.run i)))))) q78 (Rep.reidx q61 q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))) q79 (@Rep.reidx _ q10 _ _ _ q67 q73) :);
        have q81 := (Rep.reidx (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q40) q56) q73 :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q40.run (q56.run (q73.run i))))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ (fun i => q58 (q73.run i)) q82
        (Rep.reidx q59 q73) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q60 _ (fun i => q58 (q73.run i)) q83 (Rep.reidx q59 q73) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ z.L _ (fun i => q58
        (q73.run i)) q82 (Rep.reidx q59 q73) :); have q141 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q32 q33 q40) q56) q73 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)
        (Flag z p) _ f _ (fun i => q32 (q40.run (q56.run (q73.run i)))) q140 q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q142 :); have q144 := (@Transfer.Prog.models_push q73.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q122
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) q26 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q26 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q60) q60) (prune z f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q4 (q15.run (q31.run (q40.run (q56.run
        (q73.run i)))))⟩, q6 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q8 (q15.run (q31.run (q40.run (q56.run (q73.run i)))))⟩, q16 (q31.run (q40.run (q56.run (q73.run i))))⟩, q58 (q73.run i)⟩, q58 (q73.run i)⟩) (fun i =>
        Atlas.prune (q32 (q40.run (q56.run (q73.run i))))) q84 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q27 _ c _ (fun i => q41 (q56.run (q73.run i))) q144 (@Rep.reidx _ q27 _ c _
        (@Rep.reidx _ q27 _ c q41 q42 q56) q73) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec z c q60) _ x _ q74 q145 q75 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instZeroElVec._proof_1 qi1 z p q60 c) _ (@Transfer.Prog.models_push _ _ _ q27 _ c _ _ q83 (@Rep.reidx _ q27 _ c _ (@Rep.reidx _ q27 _ c q41 q42 q56) q73)) :); have q148 := (Transfer.tr_eq _ _ (Rod.hit (prune z f) x) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q76 _ q146) q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => q0 _ _ _ _ (q57 (q73.run q149)) (q58 (q73.run q149)) (q74 q149) :); (Transfer.doneBase q73.stage _
        (Transfer.finish _ _ q148 q151) :) :); (Transfer.discharge _ _ (yarn z c) _ _ q72 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage (Type 1) Type) q154 :) :); (Transfer.dischargeProof _ _ _ h _
        (Transfer.tr_not (c ∈ f) _ q55) q156 :) :); (Transfer.discharge _ _ q27 _ _ q39 q158 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q30 q159 :) :); (Transfer.discharge _ _ q18 _ _ q14 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q165 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q167 :)
      exact Transfer.doneClose _ _ q169); clear p c f prune_off h x; intro capture p capture capture capture f c h capture x); exact Atlas.prune_off h x

lemma prune_sends (f : z.Flag p) (L : z.soil p) : (z.prune f).Sends L L := by
  intro c _ m
  by_cases h : c ∈ f
  · rwa [prune_on _ h]
  · rw [prune_off _ h]; simp

def placeFlag (f : IPred (z.k.fin p)) : z.Flag p := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × (FinEmb (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Prop)) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2)
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → Prop) (fun ρ c => (delta% ρ.2) c.v) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => FinEmb (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Prop) (IPred
  (NF.fin z.k p)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))
  (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z)) f) (Flag z p) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _
                                                         let q4 := fixed StationField
                                                         let q21 := NF.fin z.k p
                                                         let q28 := IPred q21
                                                         have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q45 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q43 := (fun
                                                           (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q11 q8 :); have q41 := (fun
                                                           (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q9 q12 q10 :);
                                                           have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q40 := (fun (q15 : Reidx q1)
                                                           (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) =>
                                                           have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :);
                                                           have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q5 (q15.run i)) q18 (Rep.reidx q6 q15) :);
                                                           have q20 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _
                                                           (fun i => FinEmb (q2 (q15.run i)).K (q5 (q15.run i))) (@Transfer.Prog.models_empty q15.stage) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                           (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q22 (@Transfer.tr_std q15.stage Type Prop) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           ρ.1.2 → ρ.2) _ _ q23 :); have q39 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → FinEmb (q2 (q15.run (q25.run i))).K (q5 (q15.run (q25.run i))) → Prop)
                                                           (q27 : Rep q25.stage f q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run (q25.run i)))
                                                           (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run
                                                           (q25.run i))) q29 (Rep.reidx (Rep.reidx q6 q15) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run (q25.run i))) q30 (Rep.reidx
                                                           (Rep.reidx q8 q15) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q25.run i))) q31 (Rep.reidx (Rep.reidx q10 q15) q25) :);
                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q25.run i)) q32
                                                           (@Rep.reidx _ _ _ _ q16 q17 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2 → Prop) q28 _ f _ q26 q33 q27 :);
                                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q16 (q25.run i) (q5 (q15.run (q25.run i)))))
                                                           (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q33) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                           (fixed Prop) _ (fun i => Prop) q35 (@Transfer.tr_std q25.stage Type Prop) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :);
                                                           have q38 := (@Transfer.Prog.fits q25.stage
                                                           ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2 → Prop))
                                                           (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (fun ρ c => ρ.2 c.v) (Transfer.Prog.push
                                                           ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => FinEmb ρ.1.1.1.1.2.K ρ.1.1.1.2 → Prop) q28
                                                           (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                                           ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                           (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar)
                                                           (maps z)) f) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run i))⟩, q5 (q15.run (q25.run i))⟩, q7 (q15.run (q25.run i))⟩, q9 (q15.run (q25.run i))⟩, q16
                                                           (q25.run i)⟩, q26 i⟩) q34 q37 :); (Transfer.doneBase q25.stage _ q38 :) :); (Transfer.discharge _ _ q28 _ _ q24 q39 :) :); (Transfer.discharge _ _ (atlases z) _ _ q14 q40 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q47 :)
                                                         exact Transfer.doneClose _ _ q49))

end Params

namespace Atlas
variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}
variable {A : Atlas k₀ p n b} {I : Type} {c : A.Chip}
@[reducible] def zip (x y : c.Vec I) : c.Vec (I ⊕ I) := Sum.elim x y
end Atlas

namespace Params
variable (z : Params)

/-- Guard up through bar. -/
def Strip (x : ℝˢ) := 0 ≤ x ∧ x ≤ z.bar

theorem Width.strip {z : Params} {x} (h : z.Width x) : z.Strip x := by (set_option backward.isDefEq.respectTransparency false in
                                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                        have q4 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v z.G) (Tropic.Step.one q3)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                        have q5 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) (Tropic.Step.one q3) (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q4)
                                                                        let q7 := z.bar
                                                                        have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => x)
                                                                          fun h => Tropic.Op.sub q3 x q7) }) 3 (Tropic.Op.sub q3 x q7) 7 rfl rfl
                                                                        have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => x)
                                                                          fun h => Tropic.Op.sub q3 x q7) }) 1 q7 7 rfl rfl
                                                                        have q10 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => x)
                                                                          fun h => Tropic.Op.sub q3 x q7) }) 2 x 7 rfl rfl
                                                                        have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q3 x q7)
                                                                        have q12 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                                                        have q18 := And.right (And.right (Settings.gaps z.toSettings))
                                                                        have q19 := @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (And.left q18)
                                                                        have q22 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) q7 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                                                        have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => x)
                                                                          fun h => Tropic.Op.sub q3 x q7) }) 0 (Tropic.Step.one q3) 7 rfl rfl
                                                                        have q28 := fun (q1 : ¬Strip z x) => have q15 := (fun (q13 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 x q7)) => have q14 := (And.intro (And.left h) (@Iff.mpr _ _
                                                                          (@Tropic.Op.leSub q3 x q7) (@Tropic.Step.sign_cover q3 _ q13)) :); (q1 q14 :) :); have q16 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q8 (Classical.byContradiction q15) :);
                                                                          have q21 := (fun (q6 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q7 x) => have q17 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                          (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q6) (Tropic.Pack.spot (Nat.pow 7 3)) q16 :); (Tropic.Lin.finish q3
                                                                          ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Step.one q3) fun h => q7) (Tropic.fork q3 2 (fun h => x) fun h =>
                                                                          Tropic.Op.sub q3 x q7) }) true q7 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q3 _ 1 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0
                                                                          (@Tropic.checked q3 _ _ 7 rfl rfl) q19 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) :);
                                                                          have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q24 (And.right h) q23 (Tropic.Mag.rootMark q3 (Scale.v (d z))) :); have q26 := (Tropic.Mag.plus _ _ _ _ q25 _
                                                                          (@Tropic.Mag.weak q3 _ _ _ q7 _ q9 x _ q10 (Classical.byContradiction q21) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.twoMark q3 _)) :);
                                                                          have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (@gaps_d z))) q5 _ q26 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :)
                                                                        exact Classical.byContradiction q28)

def twin := Transfer.Prog.readType ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) ⊕ (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% z.toSettings.12))

instance : HFinite z.twin := by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ℕ → ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
                                   (nat_lit 0) Zero.toOfNat0) n) → ∀ (K0 : ℝ), 1 ≤ K0 → ∀ (hx : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L), let this := hx; let this := hf; let this := Fintype.ofFinite L; let this := he;
                                   Finite (L ⊕ L) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q95 := fun (q1 : ShelfModel.Stage) => have q93 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q91 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                      (q4.run i) = q2 (q4.run i)) => have q89 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q87 := (fun
                                      (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7 (q9.run i)) => have q85 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q83 := (fun
                                      (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q13 :); have q81 := (fun
                                      (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.T q15) => have q79 := (fun (q17 : Reidx q13.stage) (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q77 := (fun
                                      (q19 : ShelfModel.Sample → ℕ) (q20 : Rep q17.stage z.n q19) => have q75 := (fun (q21 : Reidx q17.stage) (q22 : ∀ (i : ShelfModel.Sample), q19 (q21.run i) = q19 (q21.run i)) =>
                                      have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21.stage) (@Transfer.tr_std q21.stage ℕ 0) :); have q24 := (Transfer.Prog.models_push _
                                      (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q19 (q21.run i)) q23 (Rep.reidx q20 q21) :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q43 := (Rep.reidx (Rep.reidx
                                      (Rep.reidx q12 q13) q17) q21 :); have q73 := (fun (q26 : Reidx q21.stage) (q27 : ∀ (i : ShelfModel.Sample), 0 < q19 (q21.run (q26.run i))) => have q38 := (Rep.reidx (Rep.reidx
                                      (Rep.reidx q37 q17) q21) q26 :); have q71 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q26.stage z.K0 q28) => have q69 := (fun (q30 : Reidx q26.stage) (q31 : ∀ (i : ShelfModel.Sample), q28
                                      (q30.run i) = q28 (q30.run i)) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage ℝ 1) :);
                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _ (fun i => q28 (q30.run i)) q32 (Rep.reidx q29 q30) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                      ρ.1.2 ≤ ρ.2) _ _ q33 :); have q67 := (fun (q35 : Reidx q30.stage) (q36 : ∀ (i : ShelfModel.Sample), 1 ≤ q28 (q30.run (q35.run i))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                      (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run i)))))))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
                                      (Rep.reidx q38 q30) q35) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q39 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q26) q30) q35 :); have q65 := (fun
                                      (q41 : Reidx q35.stage) (q42 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run i))))))))))).K) =>
                                      have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run i))))))))
                                      (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q44 q41) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q45 :); have q63 := (fun (q47 : Reidx q41.stage)
                                      (q48 : ∀ (i : ShelfModel.Sample), Finite (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run i)))))))))) => have q61 := (fun (q49 : Reidx q47.stage)
                                      (q50 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i))))))))))) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i)))))))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ _ _ _ _
                                      (@Rep.reidx _ _ _ _ _ (Rep.reidx q44 q41) q47) q49) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (twin z) _ (fun i => q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run i))))))))) ⊕ q11 (q13.run (q17.run (q21.run (q26.run (q30.run
                                      (q35.run (q41.run (q47.run (q49.run i)))))))))) (@Transfer.Prog.models_empty q49.stage) q52 :); have q54 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q53 :);
                                      have q59 : (∀ (q55 : ShelfModel.Sample), let this := q42 (q47.run (q49.run q55)); let this := q48 (q49.run q55); let this := Fintype.ofFinite (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run
                                        (q41.run (q47.run (q49.run q55)))))))))); let this := q50 q55; Finite (q11 (q13.run (q17.run (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run q55))))))))) ⊕ q11 (q13.run (q17.run
                                        (q21.run (q26.run (q30.run (q35.run (q41.run (q47.run (q49.run q55))))))))))) := (fun (q55 : ShelfModel.Sample) => let q56 := (q30.run (q35.run (q41.run (q47.run (q49.run q55)))) :);
                                      let q57 := (q17.run (q21.run (q26.run q56)) :); (q0 _ (q7 (q9.run (q13.run q57))) _ (q15 q57) _ (q27 q56) _ (q36 (q41.run (q47.run (q49.run q55)))) (q42 (q47.run (q49.run q55))) (q48 (q49.run q55))
                                      (q50 q55) :) :); have q60 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (twin z)) _ q54) q59 :); (Transfer.doneBase q49.stage _ q60 :) :); (Transfer.dischargeProof _ _ _
                                      (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q44 q41) q47)) q61 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _
                                      (Transfer.tr_fact (IsHFinite z.L) _ q46) q63 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q40 q65 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _
                                      (@Ambient.bound_K0 _)) _ q34 q67 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q29 q29) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q26.stage Type ℝ) q71 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q25 q73 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                      (Transfer.tr_eq _ _ _ _ _ _ q20 q20) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℕ) q77 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                      (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q81 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                      (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q85 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                      (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q87 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                      (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q89 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q91 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q93 :)
                                    exact Transfer.doneClose _ _ q95); intro fld kit L T n hn K0 hK _ _ _ _ _ _ _); infer_instance

lemma multiple_twin : z.multiple z.twin = 2 := by
  unfold multiple
  rw [div_eq_iff (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 : (Hy ℝ) := hnatCast (hcard z.L)
                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                      have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.one q5) }) 1 q2 7 rfl rfl
                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 (Tropic.Step.one q5) q2) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.one q5) }) 0 (Tropic.Op.sub q5
                        (Tropic.Step.one q5) q2) 7 rfl rfl
                      have q11 := @Iff.mp (1 ≤ q2) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Tropic.Step.one q5) q2)) (Tropic.Op.leSub q5 (Tropic.Step.one q5) q2) (Settings.lge z.toSettings)
                      have q12 := Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q10 q11
                      have q14 := Tropic.Lin.ofZero _ _ true (Tropic.Step.one q5) _ (@Tropic.Lin.radd q5 _ _ _ q10 q2 _ q8 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Tropic.Op.subRow q5 _ q2))
                      have q16 := fun (q1 : ¬q2 ≠ 0) => have q6 := (fun (q3 : ¬Tropic.Good q5 false false q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q3) :); have q7 := (Tropic.Step.of_zero q5 q2 true (Classical.byContradiction q6) :);
                        have q9 := (Tropic.Lin.ofGood _ _ _ (Tropic.Step.one q5) _ _ _ q8 q7 :); have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9 (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 7 0))) q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q13) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.pos_one q5) :)
                      exact Classical.byContradiction q16))]
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ℕ → ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) n) → ∀ (K0 : ℝ), (1 ≤ K0) → ∀ (x10 : IsTotallyComplex fld.K), ∀ (x11 : Finite L), ∀ (x12 : Nonempty L), let this : @IsTotallyComplex fld.K fld.field := x10; let this : Finite L := x11;
     let this : Fintype L := @Fintype.ofFinite L this; let this : Nonempty L := x12; @Eq Real (@Nat.cast Real Real.instNatCast (Nat.card (Sum L L))) (@HMul.hMul Real Real Real (@instHMul Real (@MulOne.toMul Real (@MulOneClass.toMulOne Real
     (@Monoid.toMulOneClass Real (@MonoidWithZero.toMonoid Real (@Semiring.toMonoidWithZero Real (@Ring.toSemiring Real (@DivisionRing.toRing Real (@Field.toDivisionRing Real Real.instField))))))))) (@Nat.cast Real Real.instNatCast
     (nat_lit 2)) (@Nat.cast Real Real.instNatCast (Nat.card L))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q13 := z.L
      have q52 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (twin z))
      have q58 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q59 := hcard q13
      have q60 := @instMulHy._proof_1 ℝ Real.instField.toDivisionRing.toMonoidWithZero.toMulOneClass.toMul 2 (hnatCast q59)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q103 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q101 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q99 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q97 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13 q11) => have q95 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) => have q38 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q93 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.T q16) => have q91 := (fun (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16
        (q18.run i)) => have q89 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage z.n q20) => have q87 := (fun (q22 : Reidx q18.stage) (q23 : ∀ (i : ShelfModel.Sample), q20 (q22.run i) = q20 (q22.run i)) =>
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q20 (q22.run i)) q24 (Rep.reidx q21 q22) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q22 :); have q85 := (fun
        (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < q20 (q22.run (q27.run i))) => have q39 := (Rep.reidx (Rep.reidx (Rep.reidx q38 q18) q22) q27 :); have q83 := (fun (q29 : ShelfModel.Sample → ℝ)
        (q30 : Rep q27.stage z.K0 q29) => have q81 := (fun (q31 : Reidx q27.stage) (q32 : ∀ (i : ShelfModel.Sample), q29 (q31.run i) = q29 (q31.run i)) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.tr_std q31.stage ℝ 1) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.K0 _ (fun i => q29 (q31.run i)) q33 (Rep.reidx q30 q31) :);
        have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q79 := (fun (q36 : Reidx q31.stage) (q37 : ∀ (i : ShelfModel.Sample), 1 ≤ q29 (q31.run (q36.run i))) => have q40 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run i)))))))))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx
        (Rep.reidx q39 q31) q36) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q40 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q27) q31) q36 :); have q77 := (fun (q42 : Reidx q36.stage)
        (q43 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run i))))))))))).K) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run i)))))))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q45 q42) :); have q47 := (Transfer.Prog.tr_readProp _
        (fun ρ => Finite ρ.2) _ _ q46 :); have q75 := (fun (q48 : Reidx q42.stage) (q49 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run i)))))))))) => have q73 := (fun
        (q50 : Reidx q48.stage) (q51 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i))))))))))) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i)))))))))) (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q45 q42) q48) q50) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (twin z) _ (fun i => q11 (q14.run
        (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i))))))))) ⊕ q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i)))))))))) (@Transfer.Prog.models_empty q50.stage) q54 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (twin z)) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (twin z)) _ (fun i => Nat.card (q11 (q14.run (q18.run (q22.run (q27.run
        (q31.run (q36.run (q42.run (q48.run (q50.run i))))))))) ⊕ q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i))))))))))) (@Transfer.Prog.models_empty q50.stage) q56 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage ℝ (Nat.cast 2)) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q13) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q13 _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q45 q42) q48) q50)) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q59 _ (fun i => Nat.card (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i)))))))))))
        (@Transfer.Prog.models_empty q50.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q59) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q59) _
        (fun i => Nat.cast (Nat.card (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run i)))))))))))) q61 q64 :); have q66 := (Transfer.tr_eq _ _ (hnatCast (hcard (twin z))) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q57) (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q65) :);
        have q71 : (∀ (q67 : ShelfModel.Sample), let this : IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67))))))))))))).K := q43 (q48.run (q50.run q67));
          let this : Finite (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67)))))))))) := q49 (q50.run q67);
          let this : Fintype (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67)))))))))) := Fintype.ofFinite (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run
          (q50.run q67)))))))))); let this : Nonempty (q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67)))))))))) := q51 q67; Nat.cast (Nat.card (q11 (q14.run (q18.run (q22.run (q27.run (q31.run
          (q36.run (q42.run (q48.run (q50.run q67))))))))) ⊕ q11 (q14.run (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67))))))))))) = HMul.hMul (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast (Nat.card (q11 (q14.run
          (q18.run (q22.run (q27.run (q31.run (q36.run (q42.run (q48.run (q50.run q67))))))))))))) := (fun (q67 : ShelfModel.Sample) => let q68 := (q31.run (q36.run (q42.run (q48.run (q50.run q67)))) :); let q69 := (q18.run (q22.run
        (q27.run q68)) :); (q0 _ (q7 (q9.run (q14.run q69))) _ (q16 q69) _ (q28 q68) _ (q37 (q42.run (q48.run (q50.run q67)))) (q43 (q48.run (q50.run q67))) (q49 (q50.run q67)) (q51 q67) :) :); (Transfer.doneBase q50.stage _
        (Transfer.finish _ _ q66 q71) :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q13 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q45 q42) q48)) q73 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q13) _ q47) q75 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q41 q77 :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _
        (@Ambient.bound_K0 _)) _ q35 q79 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q30 q30) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℝ) q83 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q26 q85 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q21 q21) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q18.stage Type ℕ) q89 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q93 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q97 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q99 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q4))) q101 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q105 :)
      exact Transfer.doneClose _ _ q107); intro fld kit L T n hn K0 hK _ _ _ _ _ _ _); rw [Nat.card_sum]; push_cast; ring

lemma modL : z.G.Mod (z.multiple z.L) := by rw [multiple_L]; (set_option backward.isDefEq.respectTransparency false in
                                                              let q2 := z.toSettings
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              let q5 := Tropic.Step.one q4
                                                              let q6 : (Tropic.Basis q4) := { base := 3, env := fun h => q5 }
                                                              have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                              have q9 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q5 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                              have q11 := fun (q1 : ¬Scale.Mod q2.G 1) => have q10 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) _ _
                                                                (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) q1 q9 _ (Tropic.Mag.zero q4 q6 (Scale.v q2.G)) (@Tropic.checked q4 q6 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q10 :)
                                                              exact Classical.byContradiction q11)
lemma modTwin : z.G.Mod (z.multiple z.twin) := by rw [multiple_twin]; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := z.toSettings
                                                                       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                       let q7 := Tropic.Step.one q6
                                                                       have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                       have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                       have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) 1 2 7 rfl rfl
                                                                       have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) 0 q7 7 rfl rfl
                                                                       have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 2)
                                                                       have q14 := Tropic.Lin.ofZero q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q13)
                                                                       have q16 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                       have q18 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) 2 q7) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 2 :);
                                                                         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :)
                                                                       have q20 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                                       have q22 := fun (q1 : ¬Scale.Mod q2.G 2) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6
                                                                         (Scale.v q2.G) 2 q7 q1) (Tropic.Mag.twoMark q6 (Scale.v q2.G)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q19 q20 :);
                                                                         (Tropic.Mag.finish _ _ q21 :)
                                                                       exact Classical.byContradiction q22)

variable [PrismAPI] {p : HPrime} {c : z.Cell p}

abbrev ground (p) := z.Land p z.twin

abbrev bigYarn (c : z.Cell p) := z.vec c z.twin
set_option maxHeartbeats 4000000 in
def zip (u v : z.yarn c) : z.bigYarn c := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) × Atlas.Chip.Vec (delta% ρ.2) (delta% (delta% ρ.1).2)) × Atlas.Chip.Vec
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Atlas.Chip.Vec (delta% (delta% (delta% ρ.1).1).2) ((delta% (delta% (delta% (delta% ρ.1).1).1).2) ⊕ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Atlas.zip
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) × Atlas.Chip.Vec (delta% ρ.2) (delta% (delta% ρ.1).2)) (fun ρ => Atlas.Chip.Vec
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (yarn z c) (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.Chip.Vec (delta% ρ.2)
  (delta% (delta% ρ.1).2)) (yarn z c) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × Type) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z)) (delta% z.toSettings.12)) c) u) v) (bigYarn z c) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               let q4 := fixed StationField
                                               let q18 := atlases z
                                               let q28 := chip z p
                                               let q42 := yarn z c
                                               have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) q4 _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q83 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q81 := (fun (q7 : ShelfModel.Sample → ℕ)
                                                 (q8 : Rep q1 z.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q11 q8 :); have q79 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) =>
                                                 have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q78 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9
                                                 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run i))
                                                 (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q19
                                                 (Rep.reidx q6 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run i)) q20 (Rep.reidx q8 q15) :); have q22 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run i)) q21 (Rep.reidx q10 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _
                                                 (maps z) _ q16 q22 q17 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q77 := (fun (q25 : Reidx q15.stage)
                                                 (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q25.run i) (q5 (q15.run (q25.run i))))) (q27 : Rep q25.stage c q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) q4 _ z.k _ (fun i => q2 (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q25.run i))) q31 (Rep.reidx (Rep.reidx q6 q15) q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7
                                                 (q15.run (q25.run i))) q32 (Rep.reidx (Rep.reidx q8 q15) q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q25.run i))) q33 (Rep.reidx
                                                 (Rep.reidx q10 q15) q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q25.run i)) q34
                                                 (@Rep.reidx _ q18 _ _ q16 q17 q25) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q28 _ c _ q26 q35 q27 :); have q75 := (fun
                                                 (q29 : ShelfModel.Sample → Type) (q30 : Rep q25.stage z.L q29) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q29 q36 q30 :);
                                                 have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q37 :); have q74 := (fun (q39 : Reidx q25.stage) (q40 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q26
                                                 (q39.run i)) (q29 (q39.run i))) (q41 : Rep q39.stage u q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q15.run (q25.run (q39.run i))))
                                                 (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5
                                                 (q15.run (q25.run (q39.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q25) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run
                                                 (q25.run (q39.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q25) q39) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q15) q25) q39 :); have q47 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q25.run (q39.run i)))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q25.run (q39.run i))) q47 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q25) q39) :);
                                                 have q49 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q28 _ c _ (fun i => q26 (q39.run i)) q48 (@Rep.reidx _ q28 _ c q26 q27 q39) :);
                                                 have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q29 (q39.run i)) q49 (Rep.reidx q30 q39) :); have q51 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q50 :); have q73 := (fun (q52 : Reidx q39.stage) (q53 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q26 (q39.run (q52.run i))) (q29 (q39.run
                                                 (q52.run i)))) (q54 : Rep q52.stage v q53) => have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q15) q25) q39) q52 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q6 q15) q25) q39) q52 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q39) q52 :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) q4 _ z.k _ (fun i => q2 (q15.run (q25.run (q39.run (q52.run i))))) (@Transfer.Prog.models_empty q52.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q25.run (q39.run (q52.run i))))) q58 q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q15.run
                                                 (q25.run (q39.run (q52.run i))))) q59 q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q9 (q15.run (q25.run (q39.run (q52.run i))))) q60
                                                 (Rep.reidx q46 q52) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q25.run (q39.run (q52.run i)))) q61
                                                 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q25) q39) q52) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
                                                 (fun i => q29 (q39.run (q52.run i))) q62 (Rep.reidx (Rep.reidx q30 q39) q52) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q28 _ c _ (fun i => q26
                                                 (q39.run (q52.run i))) q63 (@Rep.reidx _ q28 _ c _ (@Rep.reidx _ q28 _ c q26 q27 q39) q52) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q42 _ u _ (fun i =>
                                                 q40 (q52.run i)) q64 (@Rep.reidx _ q42 _ u q40 q41 q52) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q42 _ v _ q53 q65 q54 :);
                                                 have q67 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q28 _ c _ (fun i => q26 (q39.run (q52.run i))) q62 (@Rep.reidx _ q28 _ c _
                                                 (@Rep.reidx _ q28 _ c q26 q27 q39) q52) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q29 (q39.run (q52.run i)))
                                                 (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q30 q39) q52) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ ρ.2) _ _ q68 :);
                                                 have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (twin z) _ (fun i => q29 (q39.run (q52.run i)) ⊕ q29 (q39.run (q52.run i))) q67 q69 :);
                                                 have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q70 :); have q72 := (@Transfer.Prog.fits q52.stage
                                                 ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
                                                 (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Chip.Vec ρ.2 ρ.1.2) × Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (fun ρ => Atlas.Chip.Vec ρ.1.1.2 (ρ.1.1.1.2 ⊕ ρ.1.1.1.2)) (fun ρ => Atlas.zip ρ.1.2 ρ.2) (Transfer.Prog.push
                                                 ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
                                                 (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Chip.Vec ρ.2 ρ.1.2) (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q42 (Transfer.Prog.push
                                                 ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                                                 Atlas.Chip.Vec ρ.2 ρ.1.2) q42 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                                 (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q28 (Transfer.Prog.push
                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
                                                 ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                                                 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar)
                                                 (maps z)) z.L) c) u) v) (bigYarn z c) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run (q25.run (q39.run (q52.run i))))⟩, q5 (q15.run (q25.run (q39.run (q52.run i))))⟩, q7 (q15.run (q25.run
                                                 (q39.run (q52.run i))))⟩, q9 (q15.run (q25.run (q39.run (q52.run i))))⟩, q16 (q25.run (q39.run (q52.run i)))⟩, q29 (q39.run (q52.run i))⟩, q26 (q39.run (q52.run i))⟩, q40
                                                 (q52.run i)⟩, q53 i⟩) q66 q71 :); (Transfer.doneBase q52.stage _ q72 :) :); (Transfer.discharge _ _ q42 _ _ q51 q73 :) :); (Transfer.discharge _ _ q42 _ _ q38 q74 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage (Type 1) Type) q75 :) :); (Transfer.discharge _ _ q28 _ _ q24 q77 :) :); (Transfer.discharge _ _ q18 _ _ q14 q78 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q1 Type Nat.Primes) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q85 :)
                                               exact Transfer.doneClose _ _ q87))

end Params
end OAI.NumberTheory.RankCircuits.Square
