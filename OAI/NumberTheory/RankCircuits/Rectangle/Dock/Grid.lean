-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.BowGrid
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Slack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Cabin
variable {P} (X : Cabin P)

lemma crate_cover {k d : ℕ} (h : (P.e X.j : ℤ) * k + d ≤ (P.e X.j : ℤ) * X.m) :
    X.ghost ⊓ P.O ≤ P.crate k d := by
  have u : P.e X.j * k + d ≤ P.e X.j * X.m := by exact_mod_cast h
  have l : k ≤ X.m := le_of_mul_le_mul_left (by omega) (P.e_pos X.j)
  have e : d ≤ P.e X.j * (X.m-k) := by rw [Nat.mul_sub]; omega
  intro a ha
  obtain ⟨x,rfl⟩ := P.mem_O.mp ha.2
  have v := (P.atX_ι_zero X.clean).mp (P.mem_I.mp ha.1)
  rw [P.crate_ι]
  apply Ideal.mem_of_dvd _ v
  apply box_mono dvd_rfl (pow_dvd_pow P.U e)
  rw [pow_mul]
  exact box_pow (P.X_in X.j) (by dsimp; omega)
end Cabin
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def grid (i : ℕˢ) (d : z.Pulse p) (K : z.soil p) :=
  z.stroke 4 ◃ K ⊔ (z.ballast i ◃ K ⊔ z.gust d ◃ K)

lemma grid_mono (i) (d : z.Pulse p) : Monotone (z.grid i d) :=
  fun _ _ l => sup_le_sup (Wind.mono _ l) (sup_le_sup (Wind.mono _ l) (Wind.mono _ l))

lemma grid_le (i) (d : z.Pulse p) (K) : z.grid i d K ≤ K :=
  sup_le (z.gust_le ..) (sup_le (z.ballast_le_nat ..) (z.gust_le ..))

lemma grid_plain (i) (d : z.Pulse p) (s) :
    z.grid i d (z.plain s) = z.ghost s ⊔ z.grid i d z.earth := by
  rw [plain_eq]
  simp only [grid,Wind.sup,ghost_wind]
  ac_rfl

set_option maxHeartbeats 4000000 in
lemma grid_ghost (i : ℕˢ) (d : z.Pulse p) (s)
    (h : ∀ c : z.Cell p, c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    (z.bow s.a s.b).Sends (z.ghost s ⊓ z.earth) (z.grid i d z.earth) := by
  intro c x hx
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [bow,z.prune_on hc]; rw [Cell.fog_lit] at hc
    apply Land.Holds.mono _ le_sup_right
    refine (point_mem c).mp ?_ x hx
    specialize h c hc
    rw [←c.score_tempo s,←c.score_nat,←c.score_add,←hc.score_m,c.score_le] at h
    (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
       (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ), ∀ (x24 : IsTotallyComplex fld.K), ∀ (x25 : Finite L), ∀ (x26 : Nonempty L), ∀ (maps : (p : Nat.Primes) → Atlas fld p n bar), ∀ {x28 : Nat.Primes}, ∀ ⦃x29 : Atlas.Chip
       (maps x28)⦄, ∀ (x30 : Stamp), ∀ (x31 : ℕ), ∀ (x32 : Atlas.Chip (maps x28) → ℕ), (@LE.le ℤ _ (Nat.cast ((Atlas.Chip.P x29).e (Atlas.Chip.room x29 x30).j) * Nat.cast x31 + Nat.cast (x32 x29)) (Nat.cast ((Atlas.Chip.P x29).e
       (Atlas.Chip.room x29 x30).j) * Nat.cast (Atlas.Chip.room x29 x30).m)) → let a₀ := maps x28; let this := x24; let this := x25; let this := Fintype.ofFinite L; let this := x26; Atlas.pointLe x29 (Atlas.landInf (Atlas.ghost
       (maps x28) x30) (Atlas.earth (maps x28) L)) (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast x31))) (Atlas.earth (maps x28) L)) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust x32)) (Atlas.earth
       (maps x28) L))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := fixed StationField
        let q14 := z.L
        let q53 := atlases z
        let q78 := chip z p
        let q96 := Cell.tempo c s * hnatCast i
        have q97 := @instAddHy._proof_1 ℤ Int.instAdd q96 (hnatCast (ieval d c))
        have q98 := @instMulHy._proof_1 ℤ Int.instMul (Cell.tempo c s) (hnatCast i)
        have q123 := @instMulHy._proof_1 ℤ Int.instMul (Cell.tempo c s) (hnatCast (Cell.panes c s))
        have q124 := @hnatCast._proof_1 ℤ instNatCastInt (Cell.panes c s)
        let q142 : (Land z p q14) := earth z
        have q143 := @instMinLand._proof_1 qi1 z p q14 (ghost z s) q142
        let q145 := parcel z p q14
        let q151 : (Wind z p) := ballast z (hnatCast i)
        let q152 := Wind.blow q151 q142
        let q153 := Wind.blow (gust z d) q142
        have q154 := @Rod.send._proof_1 qi1 z p q14 q14 (Wind.pen q151) q142
        let q159 := rods z p q14 q14
        have q164 := @Rod.send._proof_1 qi1 z p q14 q14 (Wind.pen (gust z d)) q142
        let q172 := q152 ⊔ q153
        have q224 := fun (q1 : ShelfModel.Stage) => have q222 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q220 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q218 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q216 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
          (q10.run i)) => have q214 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14 q12) => have q212 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
          have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q210 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.n q17) => have q208 := (fun (q19 : Reidx q15.stage)
          (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage)
          (@Transfer.tr_std q19.stage ℕ 0) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q22 :); have q206 := (fun (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q204 := (fun
          (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q24.stage z.bar q26) => have q202 := (fun (q28 : Reidx q24.stage) (q29 : ∀ (i : ShelfModel.Sample), q26 (q28.run i) = q26 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx
          (Rep.reidx q30 q19) q24) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run i))))))))
          (@Transfer.Prog.models_empty q28.stage) q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q28 :); have q200 := (fun
          (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _
          (fun ρ => Finite ρ.2) _ _ q37 :); have q198 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx
          (Rep.reidx q27 q28) q34) q39 :); have q196 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run i))))))))) =>
          have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run i))))) q46
          (Rep.reidx q47 q41) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q195 := (fun (q50 : Reidx q41.stage)
          (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q17 (q19.run (q24.run (q28.run (q34.run (q39.run
          (q41.run (q50.run i)))))))) (q26 (q28.run (q34.run (q39.run (q41.run (q50.run i))))))) (q52 : Rep q50.stage (maps z) q51) => have q58 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q193 := (fun (q54 : Reidx q50.stage) (q55 : ∀ (i : ShelfModel.Sample), q51 (q54.run i) = q51 (q54.run i)) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run i))))))))))))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q58 q54) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run i))))))))) q59 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q45 q50) q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run i))))))) q60 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q41) q50) q54) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ (maps z) _ (fun i => q51 (q54.run i)) q61
          (@Rep.reidx _ q53 _ _ q51 q52 q54) :); have q138 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q36 q28) q34) q39) q41) q50) q54 :); have q191 := (fun
          (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q54.stage p q56) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q56 q62 q57 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
          (@atlas._proof_1 qi1 z p) _ q63 :); have q65 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q64 q64 :); have q190 := (fun (q66 : Reidx q54.stage) (q67 : ∀ (i : ShelfModel.Sample), q51 (q54.run (q66.run i)) (q56
          (q66.run i)) = q51 (q54.run (q66.run i)) (q56 (q66.run i))) => have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run
          (q41.run (q50.run (q54.run (q66.run i)))))))))))))) (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q54) q66) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q56 (q66.run i)) q68 (Rep.reidx q57 q66) :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q54) q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run
          (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run i)))))))))) q69 q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run (q50.run
          (q54.run (q66.run i)))))))) q71 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q41) q50) q54) q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ (maps z) _ (fun i => q51 (q54.run (q66.run i))) q72 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q51 q52 q54) q66) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q189 := (fun (q75 : Reidx q66.stage) (q76 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q54.run (q66.run (q75.run i))) (q56 (q66.run (q75.run i))))) (q77 : Rep q75.stage c q76) =>
          have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run i)))))))))))))))
          (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q54) q66) q75) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run
          (q75.run i))) q83 (Rep.reidx (Rep.reidx q57 q66) q75) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run
          (q75.run i))))))))))) q84 (@Rep.reidx _ _ _ _ _ q70 q75) :); have q86 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q47 q41) q50) q54) q66) q75 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run i))))))))) q85 q86 :); have q88 := (Transfer.Prog.models_push _
          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ (maps z) _ (fun i => q51 (q54.run (q66.run (q75.run i)))) q87 (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q51 q52 q54) q66) q75) :);
          have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q78 _ (fun i => Atlas.Chip (q51 (q54.run (q66.run
          (q75.run i))) (q56 (q66.run (q75.run i))))) (@Transfer.Prog.models_empty q75.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q90
          (@Transfer.tr_std q75.stage Type ℕ) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q187 := (fun (q79 : ShelfModel.Sample → Stamp) (q80 : Rep q75.stage s q79) => have q185 := (fun
          (q81 : ShelfModel.Sample → ℕ) (q82 : Rep q75.stage i q81) => have q184 := (fun (q93 : Reidx q75.stage) (q94 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q54.run (q66.run (q75.run (q93.run i)))) (q56 (q66.run (q75.run
          (q93.run i))))) → ℕ) (q95 : Rep q93.stage d q94) => have q99 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q54.run (q66.run (q75.run (q93.run i)))))))))))))))) (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q54) q66) q75) q93) :);
          have q100 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q66) q75) q93 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q75.run (q93.run i)))) q99 q100 :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run i)))))))))))) q101 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q70 q75) q93) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run i)))))))))) q102
          (@Rep.reidx _ _ _ _ _ q86 q93) :); have q104 := (Rep.reidx (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ _ (@Rep.reidx _ q53 _ _ q51 q52 q54) q66) q75) q93 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ (maps z) _ (fun i => q51 (q54.run (q66.run (q75.run (q93.run i))))) q103 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q78 _ c _
          (fun i => q76 (q93.run i)) q105 (@Rep.reidx _ q78 _ c q76 q77 q93) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q79 (q93.run i)) q106 (Rep.reidx q80 q93) :);
          have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.tempo._proof_1 qi1 z p c s) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Cell.tempo c s) _ (fun i => Nat.cast ((Atlas.Chip.P (q76
          (q93.run i))).e (Atlas.Chip.room (q76 (q93.run i)) (q79 (q93.run i))).j)) (@Transfer.Prog.models_empty q93.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q81 (q93.run i))
          (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q82 q93) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
          (hnatCast i) _ (fun i => Nat.cast (q81 (q93.run i))) q109 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q96 _ (fun i => Nat.cast ((Atlas.Chip.P (q76 (q93.run i))).e (Atlas.Chip.room (q76 (q93.run i))
          (q79 (q93.run i))).j) * Nat.cast (q81 (q93.run i))) (@Transfer.Prog.models_empty q93.stage) (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q112) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q78 _ (fun i => Atlas.Chip (q51 (q54.run (q66.run (q75.run (q93.run i)))) (q56 (q66.run (q75.run (q93.run i)))))) (@Transfer.Prog.models_empty q93.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q105) :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q114 (@Transfer.tr_std q93.stage Type ℕ) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q78
          (fixed ℕ)) _ d _ q94 q115 q95 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q78 _ c _ (fun i => q76 (q93.run i)) q116 (@Rep.reidx _ q78 _ c q76 q77 q93) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q78 (fixed ℕ) d c) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval d c) _ (fun i => q94 i (q76 (q93.run i))) (@Transfer.Prog.models_empty q93.stage) q118 :);
          have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt (ieval d c)) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (ieval d c)) _ (fun i => Nat.cast (q94 i (q76
          (q93.run i)))) q113 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (q96 + hnatCast (ieval d c)) _ (fun i => Nat.cast ((Atlas.Chip.P (q76 (q93.run i))).e (Atlas.Chip.room (q76 (q93.run i)) (q79
          (q93.run i))).j) * Nat.cast (q81 (q93.run i)) + Nat.cast (q94 i (q76 (q93.run i)))) (@Transfer.Prog.models_empty q93.stage) (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q121) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Cell.panes._proof_1 qi1 z p c s) _ q107 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Cell.panes c s) _ (fun i => (Atlas.Chip.room (q76 (q93.run i)) (q79 (q93.run i))).m)
          (@Transfer.Prog.models_empty q93.stage) q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast (Cell.panes c s)) _ (fun i => Nat.cast (Atlas.Chip.room (q76 (q93.run i)) (q79 (q93.run i))).m) q109
          (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q126) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (Cell.tempo c s * hnatCast (Cell.panes c s)) _ (fun i => Nat.cast ((Atlas.Chip.P (q76 (q93.run i))).e
          (Atlas.Chip.room (q76 (q93.run i)) (q79 (q93.run i))).j) * Nat.cast (Atlas.Chip.room (q76 (q93.run i)) (q79 (q93.run i))).m) q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q127) :); have q129 := (Transfer.Prog.tr_readProp _
          (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q128 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q138 q66) q75) q93 :); have q183 := (fun (q130 : Reidx q93.stage) (q131 : ∀ (i : ShelfModel.Sample), HMul.hMul (α := ℤ) (Nat.cast (PrismRaw.e
          (K := (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))).K) (v := Atlas.Chip.v (q76 (q93.run (q130.run i))))
          (toPrismRaw (Atlas.Chip.P (q76 (q93.run (q130.run i))))) (Cabin.j (v := Atlas.Chip.v (q76 (q93.run (q130.run i)))) (Atlas.Chip.room (q76 (q93.run (q130.run i))) (q79 (q93.run (q130.run i))))))) (Nat.cast (q81 (q93.run
          (q130.run i)))) + Nat.cast (q94 (q130.run i) (q76 (q93.run (q130.run i)))) ≤ HMul.hMul (α := ℤ) (Nat.cast (PrismRaw.e (K := (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run
          (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))).K) (v := Atlas.Chip.v (q76 (q93.run (q130.run i)))) (toPrismRaw (Atlas.Chip.P (q76 (q93.run (q130.run i))))) (Cabin.j (v := Atlas.Chip.v (q76 (q93.run
          (q130.run i)))) (Atlas.Chip.room (q76 (q93.run (q130.run i))) (q79 (q93.run (q130.run i))))))) (Nat.cast (Cabin.m (K := (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run
          (q66.run (q75.run (q93.run (q130.run i))))))))))))))))).K) (v := Atlas.Chip.v (q76 (q93.run (q130.run i)))) (Atlas.Chip.room (q76 (q93.run (q130.run i))) (q79 (q93.run (q130.run i))))))) => have q132 := (Rep.reidx
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q54) q66) q75) q93) q130 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run
          (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))) (@Transfer.Prog.models_empty q130.stage) q132 :); have q134 := (Transfer.Prog.models_push _
          (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q75.run (q93.run (q130.run i))))) q133 (Rep.reidx q100 q130) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))) q134 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q70 q75) q93) q130) :);
          have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))) q135 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q86 q93) q130) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ (maps z) _ (fun i => q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))) q136
          (@Rep.reidx _ q53 _ _ _ q104 q130) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run
          (q66.run (q75.run (q93.run (q130.run i)))))))))))))) q137 (Rep.reidx q139 q130) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q78 _ c _ (fun i => q76 (q93.run (q130.run i))) q140
          (@Rep.reidx _ q78 _ c _ (@Rep.reidx _ q78 _ c q76 q77 q93) q130) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ghost._proof_1 qi1 z p s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q140 (@Rep.reidx _ _ _ s _
          (Rep.reidx q80 q93) q130)) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run
          (q75.run (q93.run (q130.run i)))))))))))))) q137 (Rep.reidx q139 q130) :); have q147 := (@Transfer.Prog.models_push q130.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q145 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) (ghost z s) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run
          (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩) (fun i => Atlas.ghost (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q79 (q93.run
          (q130.run i)))) q146 q144 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@earth._proof_1 qi1 z p q14) _ q146 :); have q149 := (@Transfer.Prog.models_push q130.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q145 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q145 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) (ghost z s)) q142 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2
          (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run
          (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51
          (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, Atlas.ghost (q51 (q54.run (q66.run
          (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q79 (q93.run (q130.run i)))⟩) (fun i => Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run
          (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))) q147 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ =>
          Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q145 _ (ghost z s ⊓ q142) _ (fun i => Atlas.landInf (Atlas.ghost (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q79 (q93.run
          (q130.run i)))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run
          (q66.run (q75.run (q93.run (q130.run i)))))))))))))))) q141 (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q149) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast i) _ (fun i => Nat.cast (q81 (q93.run
          (q130.run i)))) q137 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt i) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ i _ _ (@Transfer.Prog.models_empty q130.stage) (@Rep.reidx _ _ _ i _
          (Rep.reidx q82 q93) q130))) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@ballast._proof_1 qi1 z p (hnatCast i)) _ q155 :); have q157 := (@Transfer.Prog.models_push q130.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q151 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run
          (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩) (fun i => Atlas.ballast (Nat.cast (q81 (q93.run (q130.run i))))) q140 q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Wind.pen._proof_1 qi1 z p q151) _ q157 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run
          (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))) q146 (Rep.reidx q139 q130) :); have q161 := (@Transfer.Prog.models_push q130.stage
          ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q159
          (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q14) (Wind.pen q151) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run
          (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i)))))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (Nat.cast (q81 (q93.run (q130.run i)))))) q160 q158 :); have q162 := (@Transfer.Prog.models_push q130.stage
          ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q145 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
          Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q159 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q14) (Wind.pen q151)) q142 (fun i =>
          ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run
          (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run
          (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, Atlas.Wind.pen (Atlas.ballast (Nat.cast (q81 (q93.run
          (q130.run i)))))⟩) (fun i => Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run
          (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))) q161 q148 :); have q163 := (@Transfer.Prog.models_push q130.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q145 (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q152 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run
          (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q81 (q93.run (q130.run i)))))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run
          (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))))) q146
          (Transfer.Prog.rep_read _ _ _ _ _ q154 _ q162) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@gust._proof_1 qi1 z p d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ _ q137 (@Rep.reidx _ _ _ d q94 q95 q130)) :);
          have q166 := (@Transfer.Prog.models_push q130.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
          (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) (gust z d) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run
          (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run
          (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩) (fun i => Atlas.gust (q94
          (q130.run i))) q140 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p (gust z d)) _ q166 :); have q168 := (@Transfer.Prog.models_push q130.stage
          ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q159
          (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
          (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q14) (Wind.pen (gust z d)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run
          (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i)))))))))))))⟩) (fun i => Atlas.Wind.pen (Atlas.gust (q94 (q130.run i)))) q160 q167 :); have q169 := (@Transfer.Prog.models_push q130.stage
          ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q145 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ =>
          Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q159 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q14) (Wind.pen (gust z d))) q142 (fun i =>
          ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run
          (q130.run i))))⟩, q17 (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run
          (q93.run (q130.run i))))))))))⟩, q51 (q54.run (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run
          (q130.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, Atlas.Wind.pen (Atlas.gust (q94 (q130.run i)))⟩) (fun i =>
          Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run
          (q93.run (q130.run i))))))))))))))) q168 q148 :); have q170 := (@Transfer.Prog.models_push q130.stage
          ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
          (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q145 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
          (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q145 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q14) q152) q153 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run
          (q7.run (q10.run (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))⟩, q56 (q66.run (q75.run (q93.run (q130.run i))))⟩, q17 (q19.run (q24.run
          (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))⟩, q26 (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))⟩, q51 (q54.run
          (q66.run (q75.run (q93.run (q130.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))⟩, Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast
          (Nat.cast (q81 (q93.run (q130.run i)))))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run
          (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))))⟩) (fun i => Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q94 (q130.run i)))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56
          (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))))) q163
          (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q169) :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxLand._proof_1 qi1 z p q14 q152 q153) _ q170 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
          (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q145 _ q172 _ (fun i => Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q81 (q93.run (q130.run i)))))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run
          (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i)))))))))))))))) (Atlas.Rod.send
          (Atlas.Wind.pen (Atlas.gust (q94 (q130.run i)))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run i))))) (q56 (q66.run (q75.run (q93.run (q130.run i)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run
          (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run i))))))))))))))))) q150 q171 :); have q174 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.pointLe ρ.1.1.2 ρ.1.2 ρ.2) _ _ q173 :);
          have q181 : (∀ (q175 : ShelfModel.Sample), let a₀ := q51 (q54.run (q66.run (q75.run (q93.run (q130.run q175))))) (q56 (q66.run (q75.run (q93.run (q130.run q175))))); let this := q35 (q39.run (q41.run (q50.run (q54.run (q66.run
            (q75.run (q93.run (q130.run q175)))))))); let this := q40 (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175))))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run
            (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175)))))))))))))); let this := q42 (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175)))))); Atlas.pointLe (q76 (q93.run (q130.run q175))) (Atlas.landInf
            (Atlas.ghost (q51 (q54.run (q66.run (q75.run (q93.run (q130.run q175))))) (q56 (q66.run (q75.run (q93.run (q130.run q175)))))) (q79 (q93.run (q130.run q175)))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run
            (q130.run q175))))) (q56 (q66.run (q75.run (q93.run (q130.run q175)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175))))))))))))))))
            (Atlas.landSup (Atlas.Rod.send (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q81 (q93.run (q130.run q175)))))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run q175))))) (q56 (q66.run (q75.run (q93.run
            (q130.run q175)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175)))))))))))))))) (Atlas.Rod.send (Atlas.Wind.pen (Atlas.gust (q94
            (q130.run q175)))) (Atlas.earth (q51 (q54.run (q66.run (q75.run (q93.run (q130.run q175))))) (q56 (q66.run (q75.run (q93.run (q130.run q175)))))) (q12 (q15.run (q19.run (q24.run (q28.run (q34.run (q39.run (q41.run (q50.run
            (q54.run (q66.run (q75.run (q93.run (q130.run q175)))))))))))))))))) := (fun (q175 : ShelfModel.Sample) => let q176 := (q50.run (q54.run (q66.run (q75.run (q93.run (q130.run q175))))) :); let q177 := (q41.run q176 :);
          let q178 := (q39.run q177 :); let q179 := (q28.run (q34.run q178) :); (@q0 _ (q8 (q10.run (q15.run (q19.run (q24.run q179))))) _ _ (q25 q179) _ (q35 q178) (q40 q177) (q42 q176) _ _ _ _ _ _ (q131 q175) :) :);
          have q182 := (Transfer.finish (pointLe c (ghost z s ⊓ q142) q172) _ q174 q181 :); (Transfer.doneBase q130.stage _ q182 :) :); (Transfer.dischargeProof _ _ _ h _ q129 q183 :) :); (Transfer.discharge _ _
          (Pulse z p) _ _ q92 q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage Type ℕ) q185 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage Type Stamp) q187 :) :);
          (Transfer.discharge _ _ q78 _ _ q74 q189 :) :); (Transfer.dischargeProof _ _ _ rfl _ q65 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54.stage Type Nat.Primes) q191 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ q53 _ _ _ q51 q51 q52 q52) q193 :) :); (Transfer.discharge _ _ q53 _ _ q49 q195 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q14 _ (@Rep.reidx _ _ _ _ _
          (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q196 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q14) _ q38) q198 :) :); (Transfer.dischargeProof _ _ _
          (Ambient.complex z.toAmbient) _ q33 q200 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q204 :) :);
          (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q23 q206 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q15.stage Type ℕ) q210 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q212 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q214 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q216 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q218 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q220 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q222 :)
        exact Transfer.doneClose _ _ q224); clear p grid_ghost i d s c h x hx hc; intro fld kit L n hn bar _ _ _ maps p c s i d h a₀ _ _ _ _)
    simp only [_root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_shift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inf, _root_.OAI.NumberTheory.RankCircuits.Square.gap_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pull_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_sup, _root_.OAI.NumberTheory.RankCircuits.WPrism.len_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ghost.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sup_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.jib.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.send_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.penNib_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.mul_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.nib.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.wind_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.berth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inf_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inj, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inv_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust.eq_1, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_unshift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Cabin.berth_zero, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ghost, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pointLe, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.berth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.nib, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.jib, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates,zpow_natCast]
    exact (c.room s).crate_cover h
  · rw [bow,z.prune_off hc]; simp

lemma rim_grid (i : ℕˢ) (d : z.Pulse p) :
    z.rim i ⊔ z.gust d ◃ z.stock = z.raise (z.grid i d z.earth) := by
  unfold rim stock raise
  rw [Wind.sup,←sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),sup_assoc,
    Wind.swap (z.gust d),← Wind.sup,wall,sup_comm (z.ballast _ ◃ _),sup_assoc]
  rfl

lemma ghost_pull_bow {s} {K L : z.soil p} (h : z.ghost s ≤ L) (l : K ≤ L) :
    (z.bow s.a s.b).pull K ≤ L := by
  rw [Land.le_iff]; intro c x hx
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [Rod.holds_pull,bow,z.prune_on hc] at hx; exact hx.mono l
  · exact (z.ghost_all (Cell.fog_lit.not.mp hc) x).mono h

variable {s : Slot} (hs : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s)

include hs

lemma sea_grid (i) (d : z.Pulse p) :
    z.sea ≤ z.stroke 2 ◃ z.grid i d (z.plain s) := by
  refine le_trans ?_ ((z.stroke 2).mono le_sup_left)
  rw [← Wind.mul, ← stroke_add]
  exact hs.trans (z.stroke_anti (by norm_num) _)

lemma pull_grid (i) (d : z.Pulse p) :
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) ≤
    z.stroke 2 ◃ z.grid i d (z.plain s) := by
  refine z.ghost_pull_bow ?_ (sup_le (z.sea_grid hs ..)
    ((z.stroke 2).mono (by rw [grid_plain]; exact le_sup_right)))
  rw [grid_plain,Wind.sup,ghost_wind]; exact le_sup_left

lemma stock_grid (i : ℕˢ) (d : z.Pulse p)
    (h : ∀ c : z.Cell p, c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    (z.stroke 2 ◃ z.grid i d (z.plain s)) ⊓ z.stock ≤
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) := by
  rw [Rod.pull_iff,stock,raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_grid hs ..),
    inf_comm,←Wind.inf]
  refine z.raise_send (z.bow_sends ..) ?_
  rw [grid_plain,sup_comm,sup_inf_assoc_of_le _ (z.grid_le ..)]
  exact (z.bow_sends ..).sup (z.grid_ghost i d s h)

end Params
end OAI.NumberTheory.RankCircuits.Square
