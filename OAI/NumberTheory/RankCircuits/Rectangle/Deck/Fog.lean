-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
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

def Fog (x y : ℝ) (c : A.Chip) : Prop :=
  ∃ j, x < rho p j * (A.g.cell c.i).a ∧ rho p j * (A.g.cell c.i).b < y

variable {A} {x y r s : ℝ} {c : A.Chip}
lemma Fog.mono (h : A.Fog x y c) (l : r ≤ x) (u : y ≤ s) : A.Fog r s c :=
  let ⟨j,a,b⟩ := h
  ⟨j,l.trans_lt a,b.trans_le u⟩

lemma Fog.lt (h : A.Fog x y c) : x < y :=
  let ⟨_,a,b⟩ := h
  a.trans ((mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..)).trans b)

lemma Fog.shift (h : A.Fog x y c) (k : ℤ) :
    A.Fog (x * rho p k) (y * rho p k) c := by
  obtain ⟨j,a,b⟩ := h
  refine ⟨k+j, ?_⟩
  rw [rho_add,mul_assoc,mul_assoc,mul_comm x,mul_comm y]
  exact ⟨mul_lt_mul_of_pos_left a (rho_pos ..),mul_lt_mul_of_pos_left b (rho_pos ..)⟩

lemma layer_at (I : Band) (j : ℤ) :
    A.g.At I c.i j ↔
    I.a < rho p j * (A.g.cell c.i).a ∧ rho p j * (A.g.cell c.i).b < I.b := by
  rw [Mesh.At,Band.Inside,Mesh.layer,Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]


lemma fog_band (I : Band) : A.Fog I.a I.b c ↔ c.i ∈ A.g.active I := by
  simp only [Mesh.mem_active, layer_at, Fog]

lemma fog_prefix {I : Band} (sm : Slim p I) (h : c.i ∈ A.g.active I) :
    A.Fog I.a y c ↔ rho p (A.g.lap I c.i) * (A.g.cell c.i).b < y := by
  refine ⟨?_,fun u => ⟨_,(Mesh.lap_at h).left,u⟩⟩
  rcases le_total I.b y with l|l
  · exact fun _ => (Mesh.lap_at h).right.trans_le l
  rintro ⟨j,a,b⟩
  rwa [((layer_at I _).mpr ⟨a,b.trans_le l⟩).lap sm]

lemma fog_sep {I : Band} (sm : Slim p I) (h : A.Fog x I.b c) (l : I.a ≤ x) :
    ¬ A.Fog I.a x c := by
  obtain ⟨j,a,b⟩ := h
  have k := (layer_at I _).mpr ⟨l.trans_lt a,b⟩
  rw [fog_prefix sm k.active, k.lap sm]
  exact not_lt.mpr (a.trans (mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..))).le

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def fog (x y : ℝˢ) : z.Flag p := Transfer.Prog.read ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × ℝ) × ℝ) (fun ρ => Atlas.Chip ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) → Prop) (fun ρ => Atlas.Fog ((delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) x) y) (Flag z p) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1
                                      have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                        (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                        (fixed ℕ) _ z.n _ q4 q8 q5 :); have q39 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
                                        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q38 := (fun (q12 : Reidx q1)
                                        (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage (maps z) q13) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                        StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q36 := (fun (q15 : ShelfModel.Sample → Nat.Primes)
                                        (q16 : Rep q12.stage p q15) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q21 q16 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                        (fun i => q4 (q12.run i)) q22 (Rep.reidx q5 q12) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q23 (Rep.reidx q7 q12) :);
                                        have q25 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q24 q14 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                        (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q13 i (q15 i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :);
                                        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q28 (@Transfer.tr_std q12.stage Type Prop) :);
                                        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q34 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q12.stage x q17) => have q26 := (Transfer.Prog.models_push _
                                        (fun ρ => ℝ) (fixed ℝ) _ x _ q17 q25 q18 :); have q32 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q12.stage y q19) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                        (fixed ℝ) _ y _ q19 q26 q20 :); have q31 := (@Transfer.Prog.fits q12.stage
                                        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ) (fun ρ => Atlas.Chip
                                        (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
                                        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                                        ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) x) y)
                                        (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q15 i⟩, q4 (q12.run i)⟩, q6 (q12.run i)⟩, q13 i⟩, q17 i⟩, q19 i⟩) q27 q30 :); (Transfer.doneBase q12.stage _ q31 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                        (@Transfer.tr_std q12.stage Type Nat.Primes) q36 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q43 :)
                                      exact Transfer.doneClose _ _ q45))

variable {c : z.Cell p} {x y r s : ℝˢ}

lemma fog_lt : c ∈ z.fog x y → x < y := by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ)
                                              (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {x y : ℝ} {c : Atlas.Chip (maps p)}, let a₀ := maps p;
                                              let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.Fog (maps p) x y c → x < y from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               let q26 := fixed ℝ
                                               let q52 := atlases z
                                               have q81 := @ieval._proof_1 (chip z p) (fixed Prop) (fog z x y) c
                                               have q135 := fun (q91 : ShelfModel.Stage) => have q133 := (fun (q92 : ShelfModel.Sample → StationField) (q93 : Rep q91 z.k q92) => have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 StationField) (fixed StationField) _ z.k _ q92 (@Transfer.Prog.models_empty q91) q93 :); have q131 := (fun (q94 : ShelfModel.Sample → ℕ) (q95 : Rep q91 z.n q94) =>
                                                 have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q94 q98 q95 :); have q129 := (fun (q96 : ShelfModel.Sample → ℝ) (q97 : Rep q91 z.bar q96) =>
                                                 have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ q96 q99 q97 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q100 :); have q128 := (fun (q102 : Reidx q91) (q103 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q92 (q102.run i)) p (q94
                                                 (q102.run i)) (q96 (q102.run i))) (q104 : Rep q102.stage (maps z) q103) => have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q92
                                                 (q102.run i)) (@Transfer.Prog.models_empty q102.stage) (Rep.reidx q93 q102) :); have q126 := (fun (q105 : ShelfModel.Sample → Nat.Primes) (q106 : Rep q102.stage p q105) =>
                                                 have q112 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q105 q111 q106 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q94
                                                 (q102.run i)) q112 (Rep.reidx q95 q102) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q96 (q102.run i)) q113 (Rep.reidx q97 q102) :);
                                                 have q115 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ q103 q114 q104 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q103 i (q105 i))) (@Transfer.Prog.models_empty q102.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q115) :);
                                                 have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q118 (@Transfer.tr_std q102.stage Type Prop) :);
                                                 have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q119 :); have q124 := (fun (q107 : ShelfModel.Sample → ℝ) (q108 : Rep q102.stage x q107) =>
                                                 have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ x _ q107 q115 q108 :); have q122 := (fun (q109 : ShelfModel.Sample → ℝ) (q110 : Rep q102.stage y q109) =>
                                                 have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ y _ q109 q116 q110 :); have q121 := (@Transfer.Prog.fits q102.stage
                                                 ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ) (fun ρ => Atlas.Chip
                                                 (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
                                                 ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q26 (Transfer.Prog.push
                                                 ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q26 (Transfer.Prog.push
                                                 ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push
                                                 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                 (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) x) y) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q92 (q102.run i)⟩, q105 i⟩, q94 (q102.run i)⟩, q96
                                                 (q102.run i)⟩, q103 i⟩, q107 i⟩, q109 i⟩) q117 q120 :); (Transfer.doneBase q102.stage _ q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage Type ℝ) q122 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage Type ℝ) q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102.stage Type Nat.Primes) q126 :) :);
                                                 (Transfer.discharge _ _ q52 _ _ q101 q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 Type ℝ) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q91 Type ℕ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 1) StationField) q133 :)
                                               have q192 := fun (q1 : ShelfModel.Stage) => have q190 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q188 := (fun (q4 : Reidx q1)
                                                 (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q186 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K)
                                                 (q8 : Rep q6.stage z.kit q7) => have q184 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7 (q9.run i)) => have q182 := (fun (q11 : ShelfModel.Sample → Type)
                                                 (q12 : Rep q9.stage z.L q11) => have q180 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q3 q4) q6) q9) q13 :); have q178 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.n q15) => have q176 := (fun (q17 : Reidx q13.stage)
                                                 (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
                                                 (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run i)) q19
                                                 (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q174 := (fun (q22 : Reidx q17.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < q15
                                                 (q17.run (q22.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q13) q17) q22 :); have q172 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q22.stage z.bar q24) =>
                                                 have q170 := (fun (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), q24 (q27.run i) = q24 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q17) q22) q27 :);
                                                 have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run i))))))))
                                                 (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q16 q17) q22) q27 :); have q168 := (fun (q33 : Reidx q27.stage) (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run
                                                 (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q13.run (q17.run (q22.run (q27.run (q33.run i))))))
                                                 (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :); have q166 := (fun
                                                 (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx
                                                 (Rep.reidx q25 q27) q33) q38 :); have q164 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run
                                                 (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run
                                                 (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx
                                                 (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run
                                                 (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
                                                 have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q163 := (fun (q49 : Reidx q40.stage)
                                                 (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q15 (q17.run
                                                 (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q24 (q27.run (q33.run (q38.run (q40.run (q49.run i))))))) (q51 : Rep q49.stage (maps z) q50) => have q57 := (Rep.reidx
                                                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q161 := (fun (q53 : Reidx q49.stage) (q54 : ∀ (i : ShelfModel.Sample), q50 (q53.run i) = q50
                                                 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run
                                                 (q38.run (q40.run (q49.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                                 (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) :);
                                                 have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))) q59 (@Rep.reidx _ q26 _ _ _
                                                 (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50
                                                 (q53.run i)) q60 (@Rep.reidx _ q52 _ _ q50 q51 q53) :); have q159 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) => have q62 := (Transfer.Prog.models_push _
                                                 (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p)
                                                 (atlas z p) _ _ q63 q63 :); have q158 := (fun (q65 : Reidx q53.stage) (q66 : ∀ (i : ShelfModel.Sample), q50 (q53.run (q65.run i)) (q55 (q65.run i)) = q50 (q53.run (q65.run i)) (q55
                                                 (q65.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run
                                                 (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) :);
                                                 have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) q71 (Rep.reidx q56 q65) :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ _ _
                                                 (@Rep.reidx _ _ _ _ _ q44 q49) q53) q65 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run
                                                 (q49.run (q53.run (q65.run i)))))))))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
                                                 (q65.run i)))))))) q74 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q53) q65) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run i))) q75 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) :);
                                                 have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q76 :); have q156 := (fun (q67 : ShelfModel.Sample → ℝ) (q68 : Rep q65.stage x q67) => have q154 := (fun
                                                 (q69 : ShelfModel.Sample → ℝ) (q70 : Rep q65.stage y q69) => have q153 := (fun (q78 : Reidx q65.stage) (q79 : (i : ShelfModel.Sample) → Atlas.Chip (q50 (q53.run (q65.run (q78.run i))) (q55
                                                 (q65.run (q78.run i))))) (q80 : Rep q78.stage c q79) => have q82 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run
                                                 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q78.run i))))))))))))))) (@Transfer.Prog.models_empty q78.stage) (@Rep.reidx _ _ _ _ _
                                                 (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q78.run i))) q82 (Rep.reidx
                                                 (Rep.reidx q56 q65) q78) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
                                                 (q65.run (q78.run i))))))))))) q83 (@Rep.reidx _ _ _ _ _ q73 q78) :); have q85 := (Rep.reidx (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _
                                                 (Rep.reidx q46 q40) q49) q53) q65) q78 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run
                                                 (q78.run i))))))))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run
                                                 (q78.run i)))) q86 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) q78) :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                 (ρ.2 ρ.1.1.1.2)) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q50 (q53.run (q65.run (q78.run i))) (q55
                                                 (q65.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                 Prop) q89 (@Transfer.tr_std q78.stage Type Prop) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q135) _ (@Transfer.Prog.models_push _ _ _ q26 _ y _ _
                                                 (@Transfer.Prog.models_push _ _ _ q26 _ x _ _ q87 (@Rep.reidx _ q26 _ x q67 q68 q78)) (@Rep.reidx _ q26 _ y q69 q70 q78)) :); have q137 := (@Transfer.Prog.models_push q78.stage
                                                 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (chip z p) (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (chip z p)) (fixed Prop)) (fog z x y) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q50 (q53.run (q65.run
                                                 (q78.run i))) (q55 (q65.run (q78.run i))))⟩, Prop⟩) (fun i => Atlas.Fog (q50 (q53.run (q65.run (q78.run i))) (q55 (q65.run (q78.run i)))) (q67 (q78.run i)) (q69 (q78.run i))) q90 q136 :);
                                                 have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (chip z p) _ c _ q79 q137 q80 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (fog z x y) c) _
                                                 (fun i => Atlas.Fog (q50 (q53.run (q65.run (q78.run i))) (q55 (q65.run (q78.run i)))) (q67 (q78.run i)) (q69 (q78.run i)) (q79 i)) (@Transfer.Prog.models_empty q78.stage)
                                                 (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q138) :); have q140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ x _
                                                 (fun i => q67 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q68 q78) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ y _ (fun i => q69 (q78.run i)) q141
                                                 (Rep.reidx q70 q78) :); have q143 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q142 :); have q144 := (Transfer.tr_arrow (c ∈ fog z x y) _ _ _ q140 q143 :);
                                                 have q151 : (∀ (q145 : ShelfModel.Sample), let a₀ := q50 (q53.run (q65.run (q78.run q145))) (q55 (q65.run (q78.run q145))); let this := q34 (q38.run (q40.run (q49.run (q53.run (q65.run
                                                   (q78.run q145)))))); let this := q39 (q40.run (q49.run (q53.run (q65.run (q78.run q145))))); let this := Fintype.ofFinite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run
                                                   (q49.run (q53.run (q65.run (q78.run q145)))))))))))); let this := q41 (q49.run (q53.run (q65.run (q78.run q145)))); Atlas.Fog (q50 (q53.run (q65.run (q78.run q145))) (q55 (q65.run
                                                   (q78.run q145)))) (q67 (q78.run q145)) (q69 (q78.run q145)) (q79 q145) → q67 (q78.run q145) < q69 (q78.run q145)) := (fun (q145 : ShelfModel.Sample) => let q146 := (q53.run (q65.run
                                                 (q78.run q145)) :); let q147 := (q40.run (q49.run q146) :); let q148 := (q38.run q147 :); let q149 := (q27.run (q33.run q148) :); (@q0 _ (q7 (q9.run (q13.run (q17.run (q22.run q149))))) _ _
                                                 (q23 q149) (q24 q149) (q34 q148) (q39 q147) (q41 (q49.run q146)) (q50 q146) (q55 (q65.run (q78.run q145))) (q67 (q78.run q145)) (q69 (q78.run q145)) (q79 q145) :) :);
                                                 (Transfer.doneBase q78.stage _ (Transfer.finish _ _ q144 q151) :) :); (Transfer.discharge _ _ (chip z p) _ _ q77 q153 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q65.stage Type ℝ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℝ) q156 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q158 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Nat.Primes) q159 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q52 _ _ _ q50 q50 q51 q51) q161 :) :);
                                                 (Transfer.discharge _ _ q52 _ _ q48 q163 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                                 (Rep.reidx q35 q27) q33) q38)) q164 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q37) q166 :) :); (Transfer.dischargeProof _ _ _
                                                 (Ambient.complex z.toAmbient) _ q32 q168 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q25 q25) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q22.stage Type ℝ) q172 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q21 q174 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                 (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q178 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                 (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q182 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                 (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q184 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                 (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q186 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q188 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q190 :)
                                               exact Transfer.doneClose _ _ q192); clear p c x y fog_lt; intro fld kit L n hn bar _ _ _ maps p x y c a₀ _ _ _ _); exact Atlas.Fog.lt

lemma fog_mono (l : r ≤ x) (u : y ≤ s) : c ∈ z.fog x y → c ∈ z.fog r s := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {r x : ℝ}, r ≤ x → ∀ {y s : ℝ}, y ≤ s → ∀ {c : Atlas.Chip (maps p)}, let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L;
     let this := he; Atlas.Fog (maps p) x y c → Atlas.Fog (maps p) r s c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q27 := fixed ℝ
      let q53 := atlases z
      let q54 := maps z
      let q100 := chip z p
      have q154 := fun (q110 : ShelfModel.Stage) => have q152 := (fun (q111 : ShelfModel.Sample → StationField) (q112 : Rep q110 z.k q111) => have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q111
        (@Transfer.Prog.models_empty q110) q112 :); have q150 := (fun (q113 : ShelfModel.Sample → ℕ) (q114 : Rep q110 z.n q113) => have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q113 q117 q114 :); have q148 := (fun
        (q115 : ShelfModel.Sample → ℝ) (q116 : Rep q110 z.bar q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ q115 q118 q116 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q119 :); have q147 := (fun (q121 : Reidx q110) (q122 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q111 (q121.run i)) p (q113 (q121.run i)) (q115 (q121.run i)))
        (q123 : Rep q121.stage q54 q122) => have q130 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q111 (q121.run i)) (@Transfer.Prog.models_empty q121.stage) (Rep.reidx q112 q121) :); have q145 := (fun
        (q124 : ShelfModel.Sample → Nat.Primes) (q125 : Rep q121.stage p q124) => have q131 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q124 q130 q125 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q113 (q121.run i)) q131 (Rep.reidx q114 q121) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q115 (q121.run i)) q132 (Rep.reidx q116 q121) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q122 q133 q123 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q100 _
        (fun i => Atlas.Chip (q122 i (q124 i))) (@Transfer.Prog.models_empty q121.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q134) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q137 (@Transfer.tr_std q121.stage Type Prop) :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q138 :); have q143 := (fun (q126 : ShelfModel.Sample → ℝ) (q127 : Rep q121.stage x q126) =>
        have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ q126 q134 q127 :); have q141 := (fun (q128 : ShelfModel.Sample → ℝ) (q129 : Rep q121.stage y q128) => have q136 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ y _ q128 q135 q129 :); have q140 := (@Transfer.Prog.fits q121.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ)
        (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q27
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q54) x) y) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q111 (q121.run i)⟩, q124 i⟩, q113 (q121.run i)⟩, q115 (q121.run i)⟩, q122 i⟩, q126 i⟩, q128 i⟩) q136 q139 :);
        (Transfer.doneBase q121.stage _ q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121.stage Type ℝ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121.stage Type ℝ) q143 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121.stage Type Nat.Primes) q145 :) :); (Transfer.discharge _ _ q53 _ _ q120 q147 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 Type ℝ) q148 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 Type ℕ) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 (Type 1) StationField) q152 :)
      have q208 := fun (q164 : ShelfModel.Stage) => have q206 := (fun (q165 : ShelfModel.Sample → StationField) (q166 : Rep q164 z.k q165) => have q171 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q165
        (@Transfer.Prog.models_empty q164) q166 :); have q204 := (fun (q167 : ShelfModel.Sample → ℕ) (q168 : Rep q164 z.n q167) => have q172 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q167 q171 q168 :); have q202 := (fun
        (q169 : ShelfModel.Sample → ℝ) (q170 : Rep q164 z.bar q169) => have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ q169 q172 q170 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q173 :); have q201 := (fun (q175 : Reidx q164) (q176 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q165 (q175.run i)) p (q167 (q175.run i)) (q169 (q175.run i)))
        (q177 : Rep q175.stage q54 q176) => have q184 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q165 (q175.run i)) (@Transfer.Prog.models_empty q175.stage) (Rep.reidx q166 q175) :); have q199 := (fun
        (q178 : ShelfModel.Sample → Nat.Primes) (q179 : Rep q175.stage p q178) => have q185 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q178 q184 q179 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q167 (q175.run i)) q185 (Rep.reidx q168 q175) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q169 (q175.run i)) q186 (Rep.reidx q170 q175) :);
        have q188 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q176 q187 q177 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q100 _
        (fun i => Atlas.Chip (q176 i (q178 i))) (@Transfer.Prog.models_empty q175.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q188) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q191 (@Transfer.tr_std q175.stage Type Prop) :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q197 := (fun (q180 : ShelfModel.Sample → ℝ) (q181 : Rep q175.stage r q180) =>
        have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ r _ q180 q188 q181 :); have q195 := (fun (q182 : ShelfModel.Sample → ℝ) (q183 : Rep q175.stage s q182) => have q190 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ s _ q182 q189 q183 :); have q194 := (@Transfer.Prog.fits q175.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ)
        (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q27
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q54) r) s) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q165 (q175.run i)⟩, q178 i⟩, q167 (q175.run i)⟩, q169 (q175.run i)⟩, q176 i⟩, q180 i⟩, q182 i⟩) q190 q193 :);
        (Transfer.doneBase q175.stage _ q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175.stage Type ℝ) q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175.stage Type ℝ) q197 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175.stage Type Nat.Primes) q199 :) :); (Transfer.discharge _ _ q53 _ _ q174 q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 Type ℝ) q202 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 Type ℕ) q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 (Type 1) StationField) q206 :)
      have q273 := fun (q1 : ShelfModel.Stage) => have q271 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q269 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q267 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q265 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q263 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q261 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
        have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q259 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q257 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q255 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q253 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q251 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i)))))))) (@Transfer.Prog.models_empty q28.stage) q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q249 := (fun (q34 : Reidx q28.stage)
        (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q12 (q14.run (q18.run (q23.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :);
        have q247 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q28) q34) q39 :);
        have q245 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q244 := (fun (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run
        (q50.run i))))))) (q52 : Rep q50.stage q54 q51) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q242 := (fun (q55 : Reidx q50.stage)
        (q56 : ∀ (i : ShelfModel.Sample), q51 (q55.run i) = q51 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
        (q39.run (q41.run (q50.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run
        (q41.run (q50.run (q55.run i))))))) q61 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _
        (fun i => q51 (q55.run i)) q62 (@Rep.reidx _ q53 _ q54 q51 q52 q55) :); have q240 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :); have q239 := (fun
        (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q51 (q55.run (q67.run i)) (q57 (q67.run i)) = q51 (q55.run (q67.run i)) (q57 (q67.run i))) => have q237 := (fun (q69 : ShelfModel.Sample → ℝ) (q70 : Rep q67.stage r q69) =>
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ r _ q69 (@Transfer.Prog.models_empty q67.stage) q70 :); have q235 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q67.stage x q71) =>
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ q71 q73 q72 :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q74 :); have q234 := (fun (q76 : Reidx q67.stage)
        (q77 : ∀ (i : ShelfModel.Sample), q69 (q76.run i) ≤ q71 (q76.run i)) => have q90 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) q67) q76 :); have q92 := (Rep.reidx
        (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) q76 :); have q232 := (fun (q78 : ShelfModel.Sample → ℝ) (q79 : Rep q76.stage y q78) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ q78 (@Transfer.Prog.models_empty q76.stage) q79 :); have q230 := (fun (q80 : ShelfModel.Sample → ℝ) (q81 : Rep q76.stage s q80) =>
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ s _ q80 q82 q81 :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :); have q229 := (fun (q85 : Reidx q76.stage)
        (q86 : ∀ (i : ShelfModel.Sample), q78 (q85.run i) ≤ q80 (q85.run i)) => have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
        (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q85.run i)))))))))))))))) (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) q85) :);
        have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q67) q76) q85 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run (q85.run i)))) q87 q88 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q85.run i)))))))))))) q89 (Rep.reidx q90 q85) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q85.run i)))))))))) q91 (Rep.reidx q92 q85) :); have q94 := (Rep.reidx
        (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) q85 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51
        (q55.run (q67.run (q76.run (q85.run i))))) q93 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q95 :); have q228 := (fun (q97 : Reidx q85.stage) (q98 : (i : ShelfModel.Sample) → Atlas.Chip
        (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i))))))) (q99 : Rep q97.stage c q98) => have q101 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q59 q55) q67) q76) q85) q97 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
        (q55.run (q67.run (q76.run (q85.run (q97.run i))))))))))))))))) (@Transfer.Prog.models_empty q97.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run (q85.run
        (q97.run i))))) q102 (Rep.reidx q88 q97) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q85.run
        (q97.run i))))))))))))) q103 (@Rep.reidx _ _ _ _ _ (Rep.reidx q90 q85) q97) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run
        (q76.run (q85.run (q97.run i))))))))))) q104 (@Rep.reidx _ q27 _ _ _ (Rep.reidx q92 q85) q97) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run
        (q67.run (q76.run (q85.run (q97.run i)))))) q105 (@Rep.reidx _ q53 _ q54 _ q94 q97) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q100 _ (fun i => Atlas.Chip (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i))))))) (@Transfer.Prog.models_empty q97.stage) q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q108 (@Transfer.tr_std q97.stage Type Prop) :); have q155 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q76) q85) q97 :);
        have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q71 (q76.run (q85.run (q97.run i)))) q106 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ (fun i => q78 (q85.run (q97.run i))) q156
        (Rep.reidx (Rep.reidx q79 q85) q97) :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q154) _ q157 :); have q159 := (@Transfer.Prog.models_push q97.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q100 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q100)
        (fixed Prop)) (fog z x y) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i))))))⟩, Prop⟩) (fun i => Atlas.Fog (q51 (q55.run (q67.run (q76.run
        (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i)))))) (q71 (q76.run (q85.run (q97.run i)))) (q78 (q85.run (q97.run i)))) q109 q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q100 _ c _ q98 q159 q99 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q100 (fixed Prop) (fog z x y) c) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval
        (fog z x y) c) _ (fun i => Atlas.Fog (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i)))))) (q71 (q76.run (q85.run (q97.run i)))) (q78 (q85.run (q97.run i))) (q98 i))
        (@Transfer.Prog.models_empty q97.stage) q161 :); have q163 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q162 :); have q209 := (Rep.reidx (Rep.reidx (Rep.reidx q70 q76) q85) q97 :); have q210 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q27 _ r _ (fun i => q69 (q76.run (q85.run (q97.run i)))) q106 q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ s _ (fun i => q80 (q85.run (q97.run i))) q210 (Rep.reidx (Rep.reidx q81 q85) q97) :);
        have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q208) _ q211 :); have q213 := (@Transfer.Prog.models_push q97.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q100 (fixed Prop))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q100) (fixed Prop)) (fog z r s) (fun i =>
        ⟨⟨PUnit.unit, Atlas.Chip (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i))))))⟩, Prop⟩) (fun i => Atlas.Fog (q51 (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run
        (q76.run (q85.run (q97.run i)))))) (q69 (q76.run (q85.run (q97.run i)))) (q80 (q85.run (q97.run i)))) q109 q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q100 _ c _ q98 q213 q99 :);
        have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q100 (fixed Prop) (fog z r s) c) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (fog z r s) c) _ (fun i => Atlas.Fog (q51
        (q55.run (q67.run (q76.run (q85.run (q97.run i))))) (q57 (q67.run (q76.run (q85.run (q97.run i)))))) (q69 (q76.run (q85.run (q97.run i)))) (q80 (q85.run (q97.run i))) (q98 i)) (@Transfer.Prog.models_empty q97.stage) q215 :);
        have q217 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q216 :); have q218 := (Transfer.tr_arrow (c ∈ fog z x y) (c ∈ fog z r s) _ _ q163 q217 :);
        have q226 : (∀ (q219 : ShelfModel.Sample), let a₀ := q51 (q55.run (q67.run (q76.run (q85.run (q97.run q219))))) (q57 (q67.run (q76.run (q85.run (q97.run q219))))); let this := q35 (q39.run (q41.run (q50.run (q55.run (q67.run
          (q76.run (q85.run (q97.run q219)))))))); let this := q40 (q41.run (q50.run (q55.run (q67.run (q76.run (q85.run (q97.run q219))))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q55.run (q67.run (q76.run (q85.run (q97.run q219)))))))))))))); let this := q42 (q50.run (q55.run (q67.run (q76.run (q85.run (q97.run q219)))))); Atlas.Fog (q51 (q55.run (q67.run (q76.run (q85.run (q97.run q219))))) (q57
          (q67.run (q76.run (q85.run (q97.run q219)))))) (q71 (q76.run (q85.run (q97.run q219)))) (q78 (q85.run (q97.run q219))) (q98 q219) → Atlas.Fog (q51 (q55.run (q67.run (q76.run (q85.run (q97.run q219))))) (q57 (q67.run (q76.run
          (q85.run (q97.run q219)))))) (q69 (q76.run (q85.run (q97.run q219)))) (q80 (q85.run (q97.run q219))) (q98 q219)) := (fun (q219 : ShelfModel.Sample) => let q220 := (q55.run (q67.run (q76.run (q85.run (q97.run q219)))) :);
        let q221 := (q50.run q220 :); let q222 := (q41.run q221 :); let q223 := (q39.run q222 :); let q224 := (q28.run (q34.run q223) :); (@q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q224))))) _ _ (q24 q224) (q25 q224) (q35 q223)
        (q40 q222) (q42 q221) (q51 q220) (q57 (q67.run (q76.run (q85.run (q97.run q219))))) _ _ (q77 (q85.run (q97.run q219))) _ _ (q86 (q97.run q219)) (q98 q219) :) :); (Transfer.doneBase q97.stage _ (Transfer.finish _ _ q218 q226) :) :);
        (Transfer.discharge _ _ q100 _ _ q96 q228 :) :); (Transfer.dischargeProof _ _ _ u _ q84 q229 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage Type ℝ) q230 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q76.stage Type ℝ) q232 :) :); (Transfer.dischargeProof _ _ _ l _ q75 q234 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type ℝ) q235 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q67.stage Type ℝ) q237 :) :); (Transfer.dischargeProof _ _ _ rfl _ q66 q239 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type Nat.Primes) q240 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q53 _ q54 q54 q51 q51 q52 q52) q242 :) :); (Transfer.discharge _ _ q53 _ _ q49 q244 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q245 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q38) q247 :) :); (Transfer.dischargeProof _ _ _
        (Ambient.complex z.toAmbient) _ q33 q249 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q251 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q253 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q255 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q257 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q259 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q261 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q263 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q265 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q267 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q269 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q271 :)
      exact Transfer.doneClose _ _ q273); clear p c x y r s fog_mono l u; intro fld kit L n hn bar _ _ _ maps p r x l y s u c a₀ _ _ _ _); exact fun h => Atlas.Fog.mono h l u

lemma fog_shift (x y) (k : ℤˢ) :
    z.fog (x * p.num ^ k) (y * p.num ^ k) = z.fog (p := p) x y := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (x : ℝ) (k : ℤ) (y : ℝ), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.Fog (maps p)
     (x * Nat.cast p.val ^ k) (y * Nat.cast p.val ^ k) = Atlas.Fog (maps p) x y from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q26 := fixed ℝ
      let q52 := atlases z
      let q91 := HPrime.num p ^ k
      let q92 := x * q91
      let q95 := y * q91
      have q120 := fun (q73 : ShelfModel.Stage) => have q118 := (fun (q74 : ShelfModel.Sample → StationField) (q75 : Rep q73 z.k q74) => have q80 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q74
        (@Transfer.Prog.models_empty q73) q75 :); have q116 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q73 z.n q76) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q76 q80 q77 :); have q114 := (fun
        (q78 : ShelfModel.Sample → ℝ) (q79 : Rep q73 z.bar q78) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ q78 q81 q79 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q82 :); have q113 := (fun (q84 : Reidx q73) (q85 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q74 (q84.run i)) p (q76 (q84.run i)) (q78 (q84.run i))) (q86 : Rep q84.stage
        (maps z) q85) => have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q74 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q75 q84) :); have q111 := (fun
        (q87 : ShelfModel.Sample → Nat.Primes) (q88 : Rep q84.stage p q87) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q87 q96 q88 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q76 (q84.run i)) q97 (Rep.reidx q77 q84) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q78 (q84.run i)) q98 (Rep.reidx q79 q84) :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ q85 q99 q86 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _
        (fun i => Atlas.Chip (q85 i (q87 i))) (@Transfer.Prog.models_empty q84.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q103 (@Transfer.tr_std q84.stage Type Prop) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q104 :); have q109 := (fun (q89 : ShelfModel.Sample → ℝ) (q90 : Rep q84.stage q92 q89) =>
        have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q92 _ q89 q100 q90 :); have q107 := (fun (q93 : ShelfModel.Sample → ℝ) (q94 : Rep q84.stage q95 q93) => have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q26 _ q95 _ q93 q101 q94 :); have q106 := (@Transfer.Prog.fits q84.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ)
        (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q26 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q26 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q26
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q92) q95) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q74 (q84.run i)⟩, q87 i⟩, q76 (q84.run i)⟩, q78 (q84.run i)⟩, q85 i⟩, q89 i⟩, q93 i⟩) q102 q105 :);
        (Transfer.doneBase q84.stage _ q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type ℝ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type ℝ) q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84.stage Type Nat.Primes) q111 :) :); (Transfer.discharge _ _ q52 _ _ q83 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℝ) q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℕ) q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) StationField) q118 :)
      have q128 := @instPowHy._proof_1 ℝ ℤ ZPow.toPow (HPrime.num p) k
      have q129 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q185 := fun (q141 : ShelfModel.Stage) => have q183 := (fun (q142 : ShelfModel.Sample → StationField) (q143 : Rep q141 z.k q142) => have q148 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ q142 (@Transfer.Prog.models_empty q141) q143 :); have q181 := (fun (q144 : ShelfModel.Sample → ℕ) (q145 : Rep q141 z.n q144) => have q149 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ q144 q148 q145 :); have q179 := (fun (q146 : ShelfModel.Sample → ℝ) (q147 : Rep q141 z.bar q146) => have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ q146 q149 q147 :);
        have q151 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q150 :); have q178 := (fun (q152 : Reidx q141) (q153 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q142 (q152.run i)) p
        (q144 (q152.run i)) (q146 (q152.run i))) (q154 : Rep q152.stage (maps z) q153) => have q161 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q142 (q152.run i))
        (@Transfer.Prog.models_empty q152.stage) (Rep.reidx q143 q152) :); have q176 := (fun (q155 : ShelfModel.Sample → Nat.Primes) (q156 : Rep q152.stage p q155) => have q162 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q155 q161 q156 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q144 (q152.run i)) q162 (Rep.reidx q145 q152) :); have q164 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q26 _ z.bar _ (fun i => q146 (q152.run i)) q163 (Rep.reidx q147 q152) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ q153 q164 q154 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q153 i (q155 i))) (@Transfer.Prog.models_empty q152.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q165) :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q168 (@Transfer.tr_std q152.stage Type Prop) :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q169 :); have q174 := (fun (q157 : ShelfModel.Sample → ℝ) (q158 : Rep q152.stage x q157) => have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ x _ q157 q165 q158 :); have q172 := (fun
        (q159 : ShelfModel.Sample → ℝ) (q160 : Rep q152.stage y q159) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ y _ q159 q166 q160 :); have q171 := (@Transfer.Prog.fits q152.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q26 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q26 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q26
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) x) y) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q142 (q152.run i)⟩, q155 i⟩, q144 (q152.run i)⟩, q146 (q152.run i)⟩, q153 i⟩, q157 i⟩, q159 i⟩) q167 q170 :);
        (Transfer.doneBase q152.stage _ q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152.stage Type ℝ) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152.stage Type ℝ) q174 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152.stage Type Nat.Primes) q176 :) :); (Transfer.discharge _ _ q52 _ _ q151 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 Type ℝ) q179 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 Type ℕ) q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 (Type 1) StationField) q183 :)
      have q235 := fun (q1 : ShelfModel.Stage) => have q233 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q231 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q229 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q227 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q225 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage z.L q11) => have q223 := (fun (q13 : Reidx q9.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q13 :); have q221 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q13.stage z.n q15) => have q219 := (fun (q17 : Reidx q13.stage)
        (q18 : ∀ (i : ShelfModel.Sample), q15 (q17.run i) = q15 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run i)) q19 (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q20 :); have q217 := (fun
        (q22 : Reidx q17.stage) (q23 : ∀ (i : ShelfModel.Sample), 0 < q15 (q17.run (q22.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q13) q17) q22 :); have q215 := (fun (q24 : ShelfModel.Sample → ℝ)
        (q25 : Rep q22.stage z.bar q24) => have q213 := (fun (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), q24 (q27.run i) = q24 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q17) q22) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q17) q22) q27 :); have q211 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q11 (q13.run (q17.run (q22.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q209 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q25 q27) q33) q38 :);
        have q207 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q206 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q15 (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q24 (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))
        (q51 : Rep q49.stage (maps z) q50) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q204 := (fun (q53 : Reidx q49.stage)
        (q54 : ∀ (i : ShelfModel.Sample), q50 (q53.run i) = q50 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run
        (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run
        (q33.run (q38.run (q40.run (q49.run (q53.run i))))))) q59 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run i)) q60 (@Rep.reidx _ q52 _ _ q50 q51 q53) :); have q202 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) =>
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p)
        (atlas z p) _ _ q63 q63 :); have q201 := (fun (q65 : Reidx q53.stage) (q66 : ∀ (i : ShelfModel.Sample), q50 (q53.run (q65.run i)) (q55 (q65.run i)) = q50 (q53.run (q65.run i)) (q55 (q65.run i))) =>
        have q121 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
        (q65.run i)))))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) q121
        (Rep.reidx q56 q65) :); have q123 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) q65 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q17.run (q22.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))) q122 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ z.bar _ (fun i => q24 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
        (q65.run i)))))))) q124 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q46 q40) q49) q53) q65) :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run i))) q125 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q56 q65) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q130 :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q55 (q65.run i)).val) (@Transfer.Prog.models_empty q65.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _
        (HPrime.num p) _ (fun i => Nat.cast (q55 (q65.run i)).val) (@Transfer.Prog.models_empty q65.stage) (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q132) :); have q199 := (fun (q67 : ShelfModel.Sample → ℝ) (q68 : Rep q65.stage x q67) =>
        have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ x _ q67 (@Transfer.Prog.models_empty q65.stage) q68 :); have q197 := (fun (q69 : ShelfModel.Sample → ℤ) (q70 : Rep q65.stage k q69) =>
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ k _ q69 q133 q70 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q91 _ ((fun i => Nat.cast (q55
        (q65.run i)).val ^ q69 i : (ShelfModel.Sample → ℝ)) :) q127 (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q134) :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul x q91) _ q135 :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q92 _ (fun i => q67 i * Nat.cast (q55 (q65.run i)).val ^ q69 i :) q126 q136 :); have q195 := (fun (q71 : ShelfModel.Sample → ℝ) (q72 : Rep q65.stage y q71) =>
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul y q91) _ (@Transfer.Prog.models_push _ _ _ q26 _ q91 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q26 _ y _ q71
        (@Transfer.Prog.models_empty q65.stage) q72) (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q134)) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q26 _ q95 _ (fun i => q71 i * Nat.cast (q55
        (q65.run i)).val ^ q69 i :) q137 q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q120) _ q139 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q185) _
        (@Transfer.Prog.models_push _ _ _ q26 _ y _ q71 (@Transfer.Prog.models_push _ _ _ q26 _ x _ q67 q126 q68) q72) :); have q187 := (Transfer.tr_eq _ _ (fog z q92 q95) (fog z x y) _ _ q140 q186 :);
        have q193 : (∀ (q188 : ShelfModel.Sample), let a₀ := q50 (q53.run (q65.run q188)) (q55 (q65.run q188)); let this := q34 (q38.run (q40.run (q49.run (q53.run (q65.run q188))))); let this := q39 (q40.run (q49.run (q53.run
          (q65.run q188)))); let this := Fintype.ofFinite (q11 (q13.run (q17.run (q22.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run q188))))))))))); let this := q41 (q49.run (q53.run (q65.run q188))); Atlas.Fog (q50
          (q53.run (q65.run q188)) (q55 (q65.run q188))) (q67 q188 * Nat.cast (q55 (q65.run q188)).val ^ q69 q188) (q71 q188 * Nat.cast (q55 (q65.run q188)).val ^ q69 q188) = Atlas.Fog (q50 (q53.run (q65.run q188)) (q55 (q65.run q188)))
          (q67 q188) (q71 q188) :) := (fun (q188 : ShelfModel.Sample) => let q189 := (q49.run (q53.run (q65.run q188)) :); let q190 := (q38.run (q40.run q189) :); let q191 := (q27.run (q33.run q190) :); (@q0 _ (q7 (q9.run (q13.run (q17.run
        (q22.run q191))))) _ _ (q23 q191) (q24 q191) (q34 q190) (q39 (q40.run q189)) (q41 q189) (q50 (q53.run (q65.run q188))) (q55 (q65.run q188)) (q67 q188) (q69 q188) (q71 q188) :) :); (Transfer.doneBase q65.stage _
        (Transfer.finish _ _ q187 q193) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℝ) q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℤ) q197 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type ℝ) q199 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q201 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Nat.Primes) q202 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q52 _ _ _ q50 q50 q51 q51) q204 :) :); (Transfer.discharge _ _ q52 _ _ q48 q206 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
        (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q207 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q37) q209 :) :);
        (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q32 q211 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q25 q25) q213 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q22.stage Type ℝ) q215 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q21 q217 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q16 q16) q219 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage Type ℕ) q221 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q223 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage
        (Type 1) Type) q225 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q227 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q229 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q231 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q233 :)
      exact Transfer.doneClose _ _ q235); clear p fog_shift x y k; intro fld kit L n hn bar _ _ _ maps p x k y a₀ _ _ _ _)
  funext c; apply propext
  refine ⟨fun h => ?_,fun h => h.shift k⟩
  change a₀.Fog (x * rho p k) (y * rho p k) c at h
  have e : rho p k * rho p (-k) = 1 := by rw [← rho_add,add_neg_cancel,rho,zpow_zero]
  simpa only [mul_assoc,e,mul_one] using h.shift (-k)

lemma fog_sep (hx : 0 < x) (l : x ≤ y) (u : r ≤ x * p.num) :
    c ∈ z.fog y r → c ∉ z.fog x y := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {x : ℝ}, 0 < x → ∀ {y : ℝ}, x ≤ y → ∀ {r : ℝ}, r ≤ x * Nat.cast p.val → ∀ {c : Atlas.Chip (maps p)}, let a₀ := maps p; let this := hl; let this := hf;
     let this := Fintype.ofFinite L; let this := he; Atlas.Fog (maps p) y r c → ¬Atlas.Fog (maps p) x y c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q27 := fixed ℝ
      let q53 := atlases z
      let q54 := maps z
      have q86 := @instMulHy._proof_1 ℝ Real.instMul x (HPrime.num p)
      have q88 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      let q111 := chip z p
      have q165 := fun (q121 : ShelfModel.Stage) => have q163 := (fun (q122 : ShelfModel.Sample → StationField) (q123 : Rep q121 z.k q122) => have q128 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q122
        (@Transfer.Prog.models_empty q121) q123 :); have q161 := (fun (q124 : ShelfModel.Sample → ℕ) (q125 : Rep q121 z.n q124) => have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q124 q128 q125 :); have q159 := (fun
        (q126 : ShelfModel.Sample → ℝ) (q127 : Rep q121 z.bar q126) => have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ q126 q129 q127 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q130 :); have q158 := (fun (q132 : Reidx q121) (q133 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q122 (q132.run i)) p (q124 (q132.run i)) (q126 (q132.run i)))
        (q134 : Rep q132.stage q54 q133) => have q141 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q122 (q132.run i)) (@Transfer.Prog.models_empty q132.stage) (Rep.reidx q123 q132) :); have q156 := (fun
        (q135 : ShelfModel.Sample → Nat.Primes) (q136 : Rep q132.stage p q135) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q135 q141 q136 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q124 (q132.run i)) q142 (Rep.reidx q125 q132) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q126 (q132.run i)) q143 (Rep.reidx q127 q132) :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q133 q144 q134 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q111 _
        (fun i => Atlas.Chip (q133 i (q135 i))) (@Transfer.Prog.models_empty q132.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q145) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q148 (@Transfer.tr_std q132.stage Type Prop) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q154 := (fun (q137 : ShelfModel.Sample → ℝ) (q138 : Rep q132.stage y q137) =>
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ q137 q145 q138 :); have q152 := (fun (q139 : ShelfModel.Sample → ℝ) (q140 : Rep q132.stage r q139) => have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ r _ q139 q146 q140 :); have q151 := (@Transfer.Prog.fits q132.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ)
        (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q27
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q54) y) r) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q122 (q132.run i)⟩, q135 i⟩, q124 (q132.run i)⟩, q126 (q132.run i)⟩, q133 i⟩, q137 i⟩, q139 i⟩) q147 q150 :);
        (Transfer.doneBase q132.stage _ q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type ℝ) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type ℝ) q154 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type Nat.Primes) q156 :) :); (Transfer.discharge _ _ q53 _ _ q131 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 Type ℝ) q159 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 Type ℕ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q121 (Type 1) StationField) q163 :)
      have q219 := fun (q175 : ShelfModel.Stage) => have q217 := (fun (q176 : ShelfModel.Sample → StationField) (q177 : Rep q175 z.k q176) => have q182 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q176
        (@Transfer.Prog.models_empty q175) q177 :); have q215 := (fun (q178 : ShelfModel.Sample → ℕ) (q179 : Rep q175 z.n q178) => have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q178 q182 q179 :); have q213 := (fun
        (q180 : ShelfModel.Sample → ℝ) (q181 : Rep q175 z.bar q180) => have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ q180 q183 q181 :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q184 :); have q212 := (fun (q186 : Reidx q175) (q187 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q176 (q186.run i)) p (q178 (q186.run i)) (q180 (q186.run i)))
        (q188 : Rep q186.stage q54 q187) => have q195 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q176 (q186.run i)) (@Transfer.Prog.models_empty q186.stage) (Rep.reidx q177 q186) :); have q210 := (fun
        (q189 : ShelfModel.Sample → Nat.Primes) (q190 : Rep q186.stage p q189) => have q196 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q189 q195 q190 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q178 (q186.run i)) q196 (Rep.reidx q179 q186) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q180 (q186.run i)) q197 (Rep.reidx q181 q186) :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q187 q198 q188 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q111 _
        (fun i => Atlas.Chip (q187 i (q189 i))) (@Transfer.Prog.models_empty q186.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q199) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
        (fun i => Prop) q202 (@Transfer.tr_std q186.stage Type Prop) :); have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q203 :); have q208 := (fun (q191 : ShelfModel.Sample → ℝ) (q192 : Rep q186.stage x q191) =>
        have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ q191 q199 q192 :); have q206 := (fun (q193 : ShelfModel.Sample → ℝ) (q194 : Rep q186.stage y q193) => have q201 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ y _ q193 q200 q194 :); have q205 := (@Transfer.Prog.fits q186.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ)
        (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q27 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q27
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q54) x) y) (Flag z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q176 (q186.run i)⟩, q189 i⟩, q178 (q186.run i)⟩, q180 (q186.run i)⟩, q187 i⟩, q191 i⟩, q193 i⟩) q201 q204 :);
        (Transfer.doneBase q186.stage _ q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186.stage Type ℝ) q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186.stage Type ℝ) q208 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186.stage Type Nat.Primes) q210 :) :); (Transfer.discharge _ _ q53 _ _ q185 q212 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 Type ℝ) q213 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 Type ℕ) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 (Type 1) StationField) q217 :)
      have q283 := fun (q1 : ShelfModel.Stage) => have q281 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q279 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q277 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q275 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q273 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q271 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
        have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q269 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q267 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q265 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q263 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q261 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i)))))))) (@Transfer.Prog.models_empty q28.stage) q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q259 := (fun (q34 : Reidx q28.stage)
        (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q12 (q14.run (q18.run (q23.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :);
        have q257 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q28) q34) q39 :);
        have q255 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q254 := (fun (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run
        (q50.run i))))))) (q52 : Rep q50.stage q54 q51) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q252 := (fun (q55 : Reidx q50.stage)
        (q56 : ∀ (i : ShelfModel.Sample), q51 (q55.run i) = q51 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
        (q39.run (q41.run (q50.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run
        (q41.run (q50.run (q55.run i))))))) q61 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _
        (fun i => q51 (q55.run i)) q62 (@Rep.reidx _ q53 _ q54 q51 q52 q55) :); have q250 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :); have q249 := (fun
        (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q51 (q55.run (q67.run i)) (q57 (q67.run i)) = q51 (q55.run (q67.run i)) (q57 (q67.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q67.stage) (@Transfer.tr_std q67.stage ℝ 0) :); have q247 := (fun (q69 : ShelfModel.Sample → ℝ) (q70 : Rep q67.stage x q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ x _ q69 q71 q70 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q72 :); have q246 := (fun (q74 : Reidx q67.stage) (q75 : ∀ (i : ShelfModel.Sample), 0 < q69 (q74.run i)) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q69 (q74.run i)) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q70 q74) :); have q101 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q45 q50) q55) q67) q74 :); have q103 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) q74 :); have q244 := (fun
        (q76 : ShelfModel.Sample → ℝ) (q77 : Rep q74.stage y q76) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ q76 q78 q77 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q79 :);
        have q243 := (fun (q81 : Reidx q74.stage) (q82 : ∀ (i : ShelfModel.Sample), q69 (q74.run (q81.run i)) ≤ q76 (q81.run i)) => have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q69 (q74.run (q81.run i)))
        (@Transfer.Prog.models_empty q81.stage) (Rep.reidx (Rep.reidx q70 q74) q81) :); have q89 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q67) q74) q81 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q57 (q67.run (q74.run (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q57 (q67.run (q74.run (q81.run i)))).val) (@Transfer.Prog.models_empty q81.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (HPrime.num p) _ (fun i => Nat.cast (q57
        (q67.run (q74.run (q81.run i)))).val) q87 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q92) :); have q105 := (Rep.reidx (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q74) q81 :);
        have q241 := (fun (q83 : ShelfModel.Sample → ℝ) (q84 : Rep q81.stage r q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ r _ q83 (@Transfer.Prog.models_empty q81.stage) q84 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (x * HPrime.num p) _ (fun i => q69 (q74.run (q81.run i)) * Nat.cast (q57 (q67.run (q74.run (q81.run i)))).val) q85 (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q93) :);
        have q95 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q94 :); have q240 := (fun (q96 : Reidx q81.stage) (q97 : ∀ (i : ShelfModel.Sample), q83 (q96.run i) ≤ q69 (q74.run (q81.run (q96.run i))) * Nat.cast (q57 (q67.run
        (q74.run (q81.run (q96.run i))))).val) => have q98 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q74) q81) q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run i)))))))))))))))))
        (@Transfer.Prog.models_empty q96.stage) q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q74.run (q81.run (q96.run i))))) q99 (Rep.reidx q89 q96) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run i))))))))))))) q100 (Rep.reidx
        (Rep.reidx q101 q81) q96) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run i))))))))))) q102 (Rep.reidx
        (Rep.reidx q103 q81) q96) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q74.run (q81.run (q96.run i)))))) q104
        (Rep.reidx q105 q96) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q106 :); have q220 := (Rep.reidx (Rep.reidx (Rep.reidx q70 q74) q81) q96 :); have q239 := (fun (q108 : Reidx q96.stage)
        (q109 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))) (q110 : Rep q108.stage c q109) =>
        have q112 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run
        (q108.run i)))))))))))))))))) (@Transfer.Prog.models_empty q108.stage) (@Rep.reidx _ q4 _ _ _ q98 q108) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q74.run (q81.run
        (q96.run (q108.run i)))))) q112 (Rep.reidx (Rep.reidx q89 q96) q108) :); have q114 := (Rep.reidx (Rep.reidx (Rep.reidx q101 q81) q96) q108 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16
        (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))))))))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25
        (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))))))) q115 (@Rep.reidx _ q27 _ _ _ (Rep.reidx (Rep.reidx q103 q81) q96) q108) :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i))))))) q116 (@Rep.reidx _ q53 _ q54 _ (Rep.reidx q105 q96) q108) :);
        have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q111 _ (fun i => Atlas.Chip (q51 (q55.run (q67.run
        (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))) (@Transfer.Prog.models_empty q108.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q119 (@Transfer.tr_std q108.stage Type Prop) :); have q166 := (Rep.reidx (Rep.reidx (Rep.reidx q77 q81) q96) q108 :); have q167 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ y _ (fun i => q76 (q81.run (q96.run (q108.run i)))) q117 q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ r _ (fun i => q83 (q96.run (q108.run i))) q167 (Rep.reidx (Rep.reidx q84 q96) q108) :);
        have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q165) _ q168 :); have q170 := (@Transfer.Prog.models_push q108.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q111 (fixed Prop))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q111) (fixed Prop)) (fog z y r) (fun i =>
        ⟨⟨PUnit.unit, Atlas.Chip (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))⟩, Prop⟩) (fun i => Atlas.Fog (q51 (q55.run (q67.run (q74.run (q81.run (q96.run
        (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i))))))) (q76 (q81.run (q96.run (q108.run i)))) (q83 (q96.run (q108.run i)))) q120 q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q111 _ c _ q109 q170 q110 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q111 (fixed Prop) (fog z y r) c) _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval
        (fog z y r) c) _ (fun i => Atlas.Fog (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i))))))) (q76 (q81.run (q96.run (q108.run i)))) (q83 (q96.run (q108.run i)))
        (q109 i)) (@Transfer.Prog.models_empty q108.stage) q172 :); have q174 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q173 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ x _ (fun i => q69 (q74.run (q81.run
        (q96.run (q108.run i))))) q117 (Rep.reidx q220 q108) :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ y _ (fun i => q76 (q81.run (q96.run (q108.run i)))) q221 q166 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q219) _ q222 :); have q224 := (@Transfer.Prog.models_push q108.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q111 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q111) (fixed Prop)) (fog z x y) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q51 (q55.run (q67.run (q74.run (q81.run
        (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i)))))))⟩, Prop⟩) (fun i => Atlas.Fog (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run
        (q108.run i))))))) (q69 (q74.run (q81.run (q96.run (q108.run i))))) (q76 (q81.run (q96.run (q108.run i))))) q120 q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q111 _ c _ q109 q224 q110 :);
        have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q111 (fixed Prop) (fog z x y) c) _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (fog z x y) c) _ (fun i => Atlas.Fog (q51
        (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run i)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run i))))))) (q69 (q74.run (q81.run (q96.run (q108.run i))))) (q76 (q81.run (q96.run (q108.run i)))) (q109 i))
        (@Transfer.Prog.models_empty q108.stage) q226 :); have q228 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q227 :); have q229 := (Transfer.tr_arrow (c ∈ fog z y r) _ _ _ q174 (Transfer.tr_not (c ∈ fog z x y) _ q228) :);
        have q237 : (∀ (q230 : ShelfModel.Sample), let a₀ := q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))); let this := q35 (q39.run (q41.run (q50.run
          (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230))))))))); let this := q40 (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run
          (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230))))))))))))))); let this := q42 (q50.run (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))));
          Atlas.Fog (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run q230))))))) (q76 (q81.run (q96.run (q108.run q230)))) (q83 (q96.run (q108.run q230)))
          (q109 q230) → ¬Atlas.Fog (q51 (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230)))))) (q57 (q67.run (q74.run (q81.run (q96.run (q108.run q230))))))) (q69 (q74.run (q81.run (q96.run (q108.run q230))))) (q76 (q81.run
          (q96.run (q108.run q230)))) (q109 q230)) := (fun (q230 : ShelfModel.Sample) => let q231 := (q55.run (q67.run (q74.run (q81.run (q96.run (q108.run q230))))) :); let q232 := (q50.run q231 :); let q233 := (q41.run q232 :);
        let q234 := (q39.run q233 :); let q235 := (q28.run (q34.run q234) :); (@q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q235))))) _ _ (q24 q235) (q25 q235) (q35 q234) (q40 q233) (q42 q232) (q51 q231) _ _ (q75 (q81.run (q96.run
        (q108.run q230)))) _ (q82 (q96.run (q108.run q230))) _ (q97 (q108.run q230)) (q109 q230) :) :); (Transfer.doneBase q108.stage _ (Transfer.finish _ _ q229 q237) :) :); (Transfer.discharge _ _ q111 _ _ q107 q239 :) :);
        (Transfer.dischargeProof _ _ _ u _ q95 q240 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81.stage Type ℝ) q241 :) :); (Transfer.dischargeProof _ _ _ l _ q80 q243 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q74.stage Type ℝ) q244 :) :); (Transfer.dischargeProof _ _ _ hx _ q73 q246 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type ℝ) q247 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q66 q249 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type Nat.Primes) q250 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q53 _ q54 q54 q51 q51 q52 q52) q252 :) :); (Transfer.discharge _ _ q53 _ _ q49 q254 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q255 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q38) q257 :) :); (Transfer.dischargeProof _ _ _
        (Ambient.complex z.toAmbient) _ q33 q259 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q261 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q263 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q265 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q267 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q269 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q271 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q273 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q275 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q277 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q279 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q281 :)
      exact Transfer.doneClose _ _ q283); clear p c x y r fog_sep hx l u; intro fld kit L n hn bar _ _ _ maps p x hx y l r u c a₀ _ _ _ _)
  intro h
  exact Atlas.fog_sep (I := ⟨x,r,hx,l.trans_lt (Atlas.Fog.lt h)⟩)
    (by simpa [Slim,mul_comm] using u) h l


end Params
end OAI.NumberTheory.RankCircuits.Square
