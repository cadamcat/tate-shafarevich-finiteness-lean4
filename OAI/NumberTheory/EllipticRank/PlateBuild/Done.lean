-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Distance
public import OAI.NumberTheory.EllipticRank.PlateBuild.Generic
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}
attribute [local implicit_reducible] pipes motor

/-- Test the generic output for membership. -/
def signal {r : Sensor (port A)} (hr : Valid p r) :=
  unit (check hr (d := 0) (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                               have q6 := fun (q1 : ¬Scale.Mod D 0) => Tropic.Step.cmp_z q3 (v D) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                               exact Classical.byContradiction q6)) (generic p A))

lemma sol_signal (l : Line R) {r : Sensor (port A)} (hr : Valid p r) :
    sol l (signal hr) = (scan l (generic p A)).preimage (body p A r) := by
  rw [signal,sol_unit,test_eq _ _ (generic p A) rfl]

/-- Also use that output for the card. This realizes the desired cut: membership forced,
full coverage by identity scan. -/
def assign {r : Sensor (port A)} (hr : Valid p r) : Pass p A :=
  ⟨_,_,(signal hr).prop,(generic p A).prop⟩

lemma legal_assign : Legal (@assign D G kx C h X p) := by
  unfold assign signal unit check; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 =>
    (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_mk J_2) (Plot.app (legal_port J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :) :)
       (plot_val (plot_subtype_mk (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) (legal_auto
       (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims letters)) J_2) (plot_val (plot_subtype_mk (Transfer.Prog.plot_read
       ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2) (fun ρ =>
       { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2)
       (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2)
       (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_2) (Plot.app (legal_port J_2) (Plot.app
       (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :)) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :)) (legal_auto
       (0 : NSA.Obj.El (fixed ℝ)) J_2)) (plot_val (Plot.app (legal_generic J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :)))))))))) :) (plot_val
       (Plot.app (legal_generic J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2) :) :) :) :)) :) (plot_proof fun i => Subtype.prop (signal (x_2 i))) :) (plot_proof
    fun i => Subtype.prop (generic p (x (ieval r (ieval r_1 i))))) :)

lemma flag_assign {r : Sensor (port A)} (hr : Valid p r) :
    flag (assign hr) = body p A r := by
  change scope (signal hr) (generic p A) = _
  apply le_antisymm
  · rw [scope, reach, sol_signal, Hom.image_le]
  · refine le_trans ?_ (reach_le (selfLine A))
    rw [reach, sol_signal, scan_generic]
    rw [Obj.Sub.le_iff]
    exact fun x s => Hom.mem_image.mpr ⟨x,Hom.mem_preimage.mpr (by simpa),by simp⟩

/-- Legal lifting from tight cuts to cards on probes. -/
lemma exhibit_family {P : Probe} (A : P → Wire D)
    {U : ∀ i, (on h X (A i)).Sub} (t : ∀ i, p.Tight (U i))
    (ha : Legal A) (hu : Legal U) :
    ∃ E : ∀ i, Pass p (A i), Legal E ∧ ∀ i, flag (E i) = U i := by
  obtain ⟨r,_,hr,e⟩ := encode (ha := by exact fun I => ha I) (hu := by exact fun I => hu I) p A t
  exact ⟨fun i => assign (hr i), by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_assign J) (Plot.app (ha J) a)) (Plot.app (‹Legal r› J) a)) (plot_proof fun i => hr (x i)), fun i => (flag_assign _).trans
                                      (e i)⟩

lemma exhibit {U : (on h X A).Sub} (t : p.Tight U) : ∃ E : Pass p A, flag E = U := by
  obtain ⟨_,_,e⟩ := exhibit_family (ha := by exact fun I => plot_fun fun J r x a => legal_auto A J) (hu := by exact fun I => plot_fun fun J r x a => legal_auto U J) (fun _ : Probe.solo => A) (fun _ => t)
  exact ⟨_,e (std .unit)⟩

open scoped Classical

/-- Map tight cuts to zones (arbitrary default on non-tight input). -/
def exportZone (p : Plate h X) {A : Wire D} (U : (on h X A).Sub) :=
  if t : p.Tight U then (motor p).zone (exhibit t).choose
  else (motor p).zone (assign (valid_eye p A))

lemma export_flag (E : Pass p A) : exportZone p (flag E) = (motor p).zone E := by
  rw [exportZone,dif_pos (tight_flag E)]
  exact zone_eq (exhibit (tight_flag E)).choose_spec

/-- The strictification. -/
def strict (p : Plate h X) : p.Strict where
  K := (motor p).model
  pass := exportZone p
  legal_pass := by
    suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Little.Wire D), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Obj.Sub (on h X (x i))), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), p.Tight (x_1 i)), Plot x_2 → Plot fun i => exportZone p
      (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => p4h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j))
      (Plot.reindex a_1 r_1) x_2 a_2
    refine fun P A hA U hU t ht => (?_ : Plot fun i => exportZone p (U i))
    obtain ⟨E,hE,e⟩ := exhibit_family (ha := by exact fun I => Plot.asLegal hA I) (hu := by exact fun I => Plot.asLegal hU I) A t
    have : (fun i => exportZone p (U i)) = fun i => (motor p).zone (E i) :=
      funext fun i => by rw [←e,export_flag]
    rw [this]; exact Plot.app (Plot.app (Motor.legal_zone (motor p) P) hA) (Plot.app (hE P) (plot_id P))
  dim_pass t := by
    obtain ⟨_,rfl⟩ := exhibit t
    rw [export_flag,dim_zone]
  pass_inf t v := by
    obtain ⟨_,rfl⟩ := exhibit t
    obtain ⟨_,rfl⟩ := exhibit v
    obtain ⟨_,e⟩ := exhibit (p.tight_inf t v)
    rw [←e,export_flag,export_flag,export_flag,zone_inf e]
  pass_image f _ t := by
    obtain ⟨_,rfl⟩ := exhibit t
    rw [←flag_image, export_flag, export_flag, Motor.image_zone]
  onto ha _ hv := by
    obtain ⟨E,hE,rfl⟩ := (motor p).present_zone hv
    exact ⟨fun i => flag (E i),by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_flag J) (Plot.app (ha J) a)) (Plot.app (hE J) a),fun i => tight_flag _,fun i => export_flag _⟩

/-- Plate strictification, unconditionally. -/
theorem build : Plate.Theorem := fun p => ⟨strict p⟩

end OAI.NumberTheory.EllipticRank.PlateBuild
