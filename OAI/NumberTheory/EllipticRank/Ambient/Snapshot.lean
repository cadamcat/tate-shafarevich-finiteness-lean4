-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Scenery
public import OAI.NumberTheory.EllipticRank.Ambient.Budget

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA

@[implicit_reducible] def snapshot (s : Hy Scenery) : StageData where
  k := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => (delta% ρ.2).toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed StationField) (by
           (set_option backward.isDefEq.respectTransparency false in
            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => ρ.2.toStationField) _ (fixed StationField) _ q4 (@Transfer.tr_std q1 (Type 1) StationField) :);
              (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
            exact Transfer.doneClose _ _ q8))
  kit := @Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun (ρ : (_ : PUnit.{1}) × Scenery) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
             (set_option backward.isDefEq.respectTransparency false in
              exact StationField.nf hpb0.snd.toStationField))) : ∀ (ρ : (_ : PUnit.{1}) × Scenery), NumberField (delta% ρ.2).K) ρ)) (fun ρ => (delta% ρ.2).kit) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (NF.kits (Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => (delta% ρ.2).toStationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed StationField) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => ρ.2.toStationField) _ (fixed StationField) _ q4 (@Transfer.tr_std q1 (Type 1) StationField) :);
                (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
              exact Transfer.doneClose _ _ q8)))) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → Scenery) (q7 : Rep q5 s q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q6
                (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => StationField) (fun ρ => ρ.2.toStationField) _ (fixed StationField) _ q8 (@Transfer.tr_std q5 (Type 1) StationField) :);
                (Transfer.doneBase q5 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 2) Scenery) q10 :)
              let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s
              have q15 := Transfer.doneClose _ _ q12
              let q16 := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => StationField) (fun ρ => ρ.2.toStationField) q14 (fixed StationField) q15
              have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q4 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q16 _
                (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q13 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Kit ρ.2.K) _ _ q17 :); have q19 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Scenery) (fun ρ =>
                Kit ρ.2.K) (fun ρ => ρ.2.kit) q14 (NF.kits q16) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q18 :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q20 :)
              exact Transfer.doneClose _ _ q22))
  K0 := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).K0) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℝ) (by
            (set_option backward.isDefEq.respectTransparency false in
             have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
               (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.K0) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
             exact Transfer.doneClose _ _ q8))
  n := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).dial.n) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℕ) (by
           (set_option backward.isDefEq.respectTransparency false in
            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.n) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
            exact Transfer.doneClose _ _ q8))
  bar := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).bar) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (fixed ℝ) (by
             (set_option backward.isDefEq.respectTransparency false in
              have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.bar) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
              exact Transfer.doneClose _ _ q8))
  L := Transfer.Prog.readType ((_ : PUnit.{1}) × Scenery) (fun ρ => (delta% ρ.2).L) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s)
  primes := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Finset Nat.Primes) (fun ρ => (delta% ρ.2).primes) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) (HFinset hPrimes) (by
                (set_option backward.isDefEq.respectTransparency false in
                 have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Finset Nat.Primes) (fun ρ => ρ.2.primes) _ (HFinset hPrimes) _ q4 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                   (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type _))) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
                 exact Transfer.doneClose _ _ q8))
  q := Transfer.Prog.read ((_ : PUnit.{1}) × Scenery) (fun ρ => Nat.Primes) (fun ρ => (delta% ρ.2).q) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s) hPrimes (by
           (set_option backward.isDefEq.respectTransparency false in
            have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Nat.Primes) (fun ρ => ρ.2.q) _ hPrimes _ q4 (@Transfer.tr_std q1 Type Nat.Primes) :); (Transfer.doneBase q1 _ q5 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q6 :)
            exact Transfer.doneClose _ _ q8))
  fin := by (suffices q0 : ∀ (s : Scenery), Finite s.L from (by
                set_option backward.isDefEq.respectTransparency false in
                let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × Scenery) (fun ρ => ρ.2.L) (Transfer.Prog.push PUnit.{1} (fun ρ => Scenery) (fixed Scenery) Transfer.Prog.empty s)
                have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => (q2 i).L)
                  (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :); have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite q4) _ q8) (fun (q9 : ShelfModel.Sample) => q0
                  (q2 q9)) :); (Transfer.doneBase q1 _ q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q11 :)
                exact Transfer.doneClose _ _ q13); clear s; intro s); exact s.finite
  nonempty := by (suffices q0 : ∀ (s : Scenery), Nonempty s.L from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Scenery) (q3 : Rep q1 s q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ s _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q4 :); have q7 := (Transfer.finish _ _ (Transfer.tr_nonempty _ _ q5) (fun (q6 : ShelfModel.Sample) => q0
                       (q2 q6)) :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Scenery) q8 :)
                     exact Transfer.doneClose _ _ q10); clear s; intro s); exact s.nonempty

end OAI.NumberTheory.EllipticRank.Casting
