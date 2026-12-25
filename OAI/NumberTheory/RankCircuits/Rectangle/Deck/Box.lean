-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Planes
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Cross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

/-- Rectangle denominator, horizontal and vertical principal generators. -/
def wall (j r : ℕˢ) : z.soil p :=
  z.ballast j ◃ z.earth ⊔ z.stroke r ◃ z.earth

lemma wall_8 (j) : z.wall j 8 = z.crates (p := p) j :=
  (z.crates_formula j).symm

lemma wall_sea : z.wall (p := p) (z.countMaster p) 8 = z.sea := by
  rw [wall_8,crates_master]

lemma wall_anti {i j r s} (l : i ≤ j) (u : r ≤ s) :
    z.wall (p := p) j s ≤ z.wall i r :=
  sup_le_sup (z.ballast_anti (by (suffices q0 : ∀ {i j : ℕ}, i ≤ j → LE.le (α := ℤ) (Nat.cast i) (Nat.cast j) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :);
                                       have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                       have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hnatCast._proof_1 ℤ instNatCastInt i) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast i) _ (fun i => Nat.cast (q2 (q9.run i)))
                                       (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage)
                                       (Rep.reidx q5 q9) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt j) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _
                                       (fun i => Nat.cast (q4 (q9.run i))) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0
                                       (q10 q18)) :); (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                     exact Transfer.doneClose _ _ q25); clear i j l; intro i j l); exact_mod_cast l) _) (z.stroke_anti u _)

lemma sea_wall {j r} (l : j ≤ z.countMaster p) (u : r ≤ 8) :
    z.sea ≤ z.wall (p := p) j r := by
  rw [← z.wall_sea]; exact z.wall_anti l u

lemma wall_earth (j r) : z.wall (p := p) j r ≤ z.earth :=
  sup_le (z.ballast_le_nat ..) (z.gust_le ..)

lemma wall_cross (j r s) :
    z.wall j (r+s) ⊓ (z.stroke r ◃ z.earth) =
      z.stroke r ◃ z.wall (p := p) j s := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (j r s : ℕ), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.landInf (Atlas.landSup
     (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast j))) (Atlas.earth (maps p) L)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => (r + s) * Atlas.Chip.beat c)) (Atlas.earth (maps p) L))) (Atlas.Rod.send (Atlas.Wind.pen
     (Atlas.gust fun c => r * Atlas.Chip.beat c)) (Atlas.earth (maps p) L)) = Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => r * Atlas.Chip.beat c)) (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast j)))
     (Atlas.earth (maps p) L)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => s * Atlas.Chip.beat c)) (Atlas.earth (maps p) L))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := z.L
      let q72 := r + s
      let q73 : (Wind z p) := stroke z r
      let q74 : (Land z p q13) := earth z
      have q75 := @instMinLand._proof_1 qi1 z p q13 (wall z j q72) (Wind.blow q73 q74)
      let q84 : (Wind z p) := ballast z (hnatCast j)
      let q85 := Wind.blow q84 q74
      let q86 : (Wind z p) := stroke z q72
      have q87 := @instMaxLand._proof_1 qi1 z p q13 q85 (Wind.blow q86 q74)
      have q88 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q84) q74
      let q96 := rods z p q13 q13
      let q100 := parcel z p q13
      have q103 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q86) q74
      have q117 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q73) q74
      have q126 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q73) (wall z j s)
      let q127 : (Wind z p) := stroke z s
      have q128 := @instMaxLand._proof_1 qi1 z p q13 q85 (Wind.blow q127 q74)
      have q129 := @Rod.send._proof_1 qi1 z p q13 q13 (Wind.pen q127) q74
      have q187 := fun (q1 : ShelfModel.Stage) => have q185 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q183 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q181 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q179 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q177 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13 q11) => have q175 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q173 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q171 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q169 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q23 :); have q167 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q165 := (fun (q27 : Reidx q23.stage) (q28 : ∀ (i : ShelfModel.Sample), q25 (q27.run i) = q25 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q18) q23) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q27 :); have q163 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
        (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q161 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q38 :);
        have q159 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q158 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q25 (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))
        (q51 : Rep q49.stage (maps z) q50) => have q56 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q156 := (fun (q52 : Reidx q49.stage)
        (q53 : ∀ (i : ShelfModel.Sample), q50 (q52.run i) = q50 (q52.run i)) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))))))))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q56 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))))) q57 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run i))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run i)) q59 (@Rep.reidx _ _ _ _ q50 q51 q52) :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q35 q27) q33) q38) q40) q49) q52 :); have q154 := (fun (q54 : ShelfModel.Sample → Nat.Primes) (q55 : Rep q52.stage p q54) => have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q54 q60 q55 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q61 :); have q63 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q62 q62 :); have q153 := (fun
        (q64 : Reidx q52.stage) (q65 : ∀ (i : ShelfModel.Sample), q50 (q52.run (q64.run i)) (q54 (q64.run i)) = q50 (q52.run (q64.run i)) (q54 (q64.run i))) => have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))) (@Transfer.Prog.models_empty q64.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q56 q52) q64) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q54 (q64.run i)) q76 (Rep.reidx q55 q64) :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q44 q49) q52) q64 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))) q79 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) q64) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run
        (q64.run i))) q80 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q50 q51 q52) q64) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q81 (Rep.reidx q82 q64) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q81 (Rep.reidx q82 q64) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))) q83 (Rep.reidx q82 q64) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p q13) _ q83 :); have q151 := (fun
        (q66 : ShelfModel.Sample → ℕ) (q67 : Rep q64.stage j q66) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q66 (@Transfer.Prog.models_empty q64.stage) q67 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt j) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i => Nat.cast (q66 i)) q81 q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ballast._proof_1 qi1 z p (hnatCast j)) _ q91 :); have q94 := (@Transfer.Prog.models_push q64.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q84 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.ballast (Nat.cast (q66 i))) q93 q92 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q84) _ q94 :); have q98 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q84) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) q97 q95 :); have q101 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q100 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q84)) q74 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))⟩) (fun i => Atlas.earth (q50 (q52.run (q64.run i))
        (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q98 q99 :); have q102 := (@Transfer.Prog.models_push q64.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q100 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q85 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast
        (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q83
        (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q101) :); have q149 := (fun (q68 : ShelfModel.Sample → ℕ) (q69 : Rep q64.stage r q68) => have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ q68
        (@Transfer.Prog.models_empty q64.stage) q69 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q68 q81 q69) :);
        have q119 := (@Transfer.Prog.models_push q64.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)
        (Pulse z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z r) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩) (fun i c => q68 i * Atlas.Chip.beat c) q81 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p
        (rhythm z r)) _ q119 :); have q121 := (@Transfer.Prog.models_push q64.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q73 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.gust fun c =>
        q68 i * Atlas.Chip.beat c) q93 q120 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q73) _ q121 :); have q123 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q73) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust fun c => q68 i * Atlas.Chip.beat c)) q97 q122 :); have q124 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q100 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q73)) q74 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => q68 i * Atlas.Chip.beat c)⟩) (fun i => Atlas.earth (q50 (q52.run
        (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q123 q99 :); have q147 := (fun (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q64.stage s q70) =>
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q70 q104 q71 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat r s) _ q105 :); have q107 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q72 _ (fun i => q68 i + q70 i) q81 q106 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p q72) _ q107 :); have q109 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z q72) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩) (fun i c => (q68 i + q70 i) * Atlas.Chip.beat c) q81 q108 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p (rhythm z q72)) _ q109 :);
        have q111 := (@Transfer.Prog.models_push q64.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q86 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.gust fun c =>
        (q68 i + q70 i) * Atlas.Chip.beat c) q93 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q86) _ q111 :); have q113 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q86) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust fun c => (q68 i + q70 i) * Atlas.Chip.beat c)) q97 q112 :); have q114 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q100 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q86)) q74 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => (q68 i + q70 i) * Atlas.Chip.beat c)⟩) (fun i => Atlas.earth (q50
        (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q113 q99 :); have q115 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q100 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q100 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q85) (Wind.blow q86 q74) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q52.run (q64.run i))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => (q68 i + q70 i) * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q102 (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q114) :); have q116 := (@Transfer.Prog.models_push q64.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q100 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) (wall z j q72) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run
        (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.landSup (Atlas.Rod.send
        (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))
        (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => (q68 i + q70 i) * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q52.run (q64.run i)))))))))))))) q83 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q115) :); have q125 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q100 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q100 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) (wall z j q72)) (Wind.blow q73 q74) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => (q68 i + q70 i) * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q68 i * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11
        (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q116 (Transfer.Prog.rep_read _ _ _ _ _ q117 _ q124) :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _
        (@rhythm._proof_1 qi1 z p s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ q70 q81 q71) :); have q131 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩) (fun i c => q70 i * Atlas.Chip.beat c) q81 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p (rhythm z s)) _ q131 :);
        have q133 := (@Transfer.Prog.models_push q64.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q127 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.gust fun c =>
        q70 i * Atlas.Chip.beat c) q93 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p q127) _ q133 :); have q135 := (@Transfer.Prog.models_push q64.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q127) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))⟩, q25 (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust fun c => q70 i * Atlas.Chip.beat c)) q97 q134 :); have q136 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q100 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q127)) q74 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => q70 i * Atlas.Chip.beat c)⟩) (fun i => Atlas.earth (q50 (q52.run
        (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))) q135 q99 :); have q137 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q100 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q100 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q85) (Wind.blow q127 q74) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run
        (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q52.run (q64.run i))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q70 i * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))))) q102 (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q136) :); have q138 := (@Transfer.Prog.models_push q64.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q100 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q96 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (Wind.pen q73)) (wall z j s) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
        (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))⟩, q54 (q64.run i)⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))⟩, q50 (q52.run (q64.run i))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i))))))))))⟩, Atlas.Wind.pen (Atlas.gust fun c => q68 i * Atlas.Chip.beat c)⟩) (fun i => Atlas.landSup
        (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 i)))) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q70 i * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run i)) (q54 (q64.run i))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run i)))))))))))))) q123 (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q137) :); have q139 := (Transfer.tr_eq _ _ _ (Wind.blow q73 (wall z j s)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q125)
        (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q138) :); have q145 : (∀ (q140 : ShelfModel.Sample), let a₀ := q50 (q52.run (q64.run q140)) (q54 (q64.run q140)); let this := q34 (q38.run (q40.run (q49.run (q52.run (q64.run q140)))));
                                                             let this := q39 (q40.run (q49.run (q52.run (q64.run q140)))); let this := Fintype.ofFinite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
                                                             (q64.run q140))))))))))); let this := q41 (q49.run (q52.run (q64.run q140))); Atlas.landInf (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q66 q140))))
                                                             (Atlas.earth (q50 (q52.run (q64.run q140)) (q54 (q64.run q140))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q140)))))))))))))
                                                             (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => (q68 q140 + q70 q140) * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run q140)) (q54 (q64.run q140))) (q11 (q14.run
                                                             (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q140)))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c =>
                                                             q68 q140 * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run q140)) (q54 (q64.run q140))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
                                                             (q52.run (q64.run q140))))))))))))) = Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q68 q140 * Atlas.Chip.beat c)) (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen
                                                             (Atlas.ballast (Nat.cast (q66 q140)))) (Atlas.earth (q50 (q52.run (q64.run q140)) (q54 (q64.run q140))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
                                                             (q49.run (q52.run (q64.run q140))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust fun c => q70 q140 * Atlas.Chip.beat c)) (Atlas.earth (q50 (q52.run (q64.run q140)) (q54
                                                             (q64.run q140))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run q140))))))))))))))) := (fun (q140 : ShelfModel.Sample) =>
        let q141 := (q49.run (q52.run (q64.run q140)) :); let q142 := (q38.run (q40.run q141) :); let q143 := (q27.run (q33.run q142) :); (@q0 _ (q7 (q9.run (q14.run (q18.run (q23.run q143))))) _ _ (q24 q143) (q25 q143) (q34 q142) (q39
        (q40.run q141)) (q41 q141) (q50 (q52.run (q64.run q140))) (q54 (q64.run q140)) (q66 q140) (q68 q140) (q70 q140) :) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q139 q145) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q64.stage Type ℕ) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℕ) q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type ℕ) q151 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q63 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage Type Nat.Primes) q154 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q50 q50 q51 q51) q156 :) :); (Transfer.discharge _ _ (atlases z) _ _ q48 q158 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q13 _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q159 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q13) _ q37) q161 :) :); (Transfer.dischargeProof _ _ _
        (Ambient.complex z.toAmbient) _ q32 q163 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q167 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q169 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q173 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q177 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q179 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q181 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q183 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q185 :)
      exact Transfer.doneClose _ _ q187); clear p wall_cross j r s; intro fld kit L n hn bar _ _ _ maps p j r s a₀ _ _ _ _); funext c
  simp only [_root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_shift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inf, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pull_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_sup, _root_.OAI.NumberTheory.RankCircuits.WPrism.len_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sup_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.send_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.penNib_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.mul_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.wind_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inf_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inj, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inv_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust.eq_1, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_unshift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pointLe, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates,zpow_natCast,add_mul]
  exact c.P.crate_cross ..

lemma wall_2 (j) :
    z.wall j 8 ⊔ (z.stroke 2 ◃ z.earth) = z.wall (p := p) j 2 := by
  rw [wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]; rfl

lemma wall_6 (j) :
    z.wall j 8 ⊔ (z.stroke 4 ◃ z.wall j 2) = z.wall (p := p) j 6 := by
  rw [wall,wall, Wind.sup, ← Wind.mul _ (z.stroke 2), ← z.stroke_add,
    ← sup_assoc, sup_of_le_left ((z.gust_le ..).trans le_sup_left),
    sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
  norm_num; rfl

/-- Move from the zero line to the start of the film strip. -/
def raise (K : z.soil p) : z.soil p := z.sea ⊔ (z.stroke 2 ◃ K)

lemma raise_mono : Monotone (z.raise (p := p)) :=
  fun _ _ l => sup_le_sup le_rfl ((z.stroke 2).mono l)

lemma raise_earth : z.raise (p := p) z.earth = z.wall (z.countMaster p) 2 := by
  rw [raise,← z.wall_sea,z.wall_2]

lemma cross_6 {j} (l : j ≤ z.countMaster p) :
    z.wall j 6 ⊓ z.raise z.earth = z.raise (p := p) (z.wall j 4) := by
  rw [raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_wall l (by norm_num)),inf_comm,
    show (6:ℕˢ) = 2+4 by norm_num, z.wall_cross]
  rfl

end Params
end OAI.NumberTheory.RankCircuits.Square
