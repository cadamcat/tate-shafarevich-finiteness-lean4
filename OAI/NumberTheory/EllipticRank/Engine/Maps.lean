-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Band
public import OAI.NumberTheory.EllipticRank.Engine.Locked

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

variable (H)

/-- Image ticket by composing output. Can work with socket solutions,
which commute with wiring. -/
def image (E : H.Ticket A) (f : K.Arr A B) : H.Ticket B :=
  ⟨E.g,H.send f E.x,E.ok,E.good.send f⟩

/-- Kernel ticket by imposing a locked constraint. -/
def cutBy (E : H.Ticket A) (f : K.Arr A B) : H.Ticket A :=
  E.plus (H.ok_eye (E.good.send f))

theorem legal_image : Legal (@image _ _ _ _ H) := by unfold image; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → K.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                       (x_1 : Obj.El ↑J_1 → K.Wire) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : Obj.El ↑J_2) → Ticket H (x (ieval r (ieval r_1 j))))
                                                       (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : Obj.El ↑J_3) → K.Arr (x (ieval r (ieval r_1 (ieval r_2 j)))) (x_1 (ieval r_1 (ieval r_2 j))))
                                                       (a : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_mk J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                       (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Card.legal_g J_3) (Plot.app (H.legal_port J_3) (Plot.app
                                                       (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3)
                                                       (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                                       (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›) (Plot.app (Plot.app (Card.legal_x J_3) (Plot.app (H.legal_port J_3) (Plot.app
                                                       (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app
                                                       (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun (i : Obj.El ↑J_3) =>
                                                       (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G} (H : Motor b K) {A : K.Wire} (E : Ticket H A) => E.ok) H (x_2 (ieval r_2 i)))) (plot_proof fun (i : Obj.El ↑J_3) =>
  (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G} (H : Motor b K) {A B : K.Wire} (E : Ticket H A) (f : K.Arr A B) => Budget.Good.send E.good f) H (x_2 (ieval r_2 i)) (x_3 i))
set_option maxHeartbeats 4000000 in
theorem legal_cutBy : Legal (@cutBy _ _ _ _ H) := by unfold cutBy; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : Obj.El (↑J ⟶ᵢ ↑I)) (x : Obj.El ↑J → K.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : Obj.El (↑J_1 ⟶ᵢ ↑J))
                                                       (x_1 : Obj.El ↑J_1 → K.Wire) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : (j : Obj.El ↑J_2) → Ticket H (x (ieval r (ieval r_1 j))))
                                                       (a : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : Obj.El (↑J_3 ⟶ᵢ ↑J_2)) (x_3 : (j : Obj.El ↑J_3) → K.Arr (x (ieval r (ieval r_1 (ieval r_2 j)))) (x_1 (ieval r_1 (ieval r_2 j))))
                                                       (a : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (Card.legal_plus J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
  (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => Finset ρ.1.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun
  (ρ : (_ : PUnit.{1}) × Type 1) => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty (claims s)) J_3) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun
  (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) => Alphabet.Claim ρ.1.1.1.1.2) (fun
  (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push
  ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (Transfer.Prog.plot_push
  ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun
  (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) => ρ.1.2.Sensor ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun (ρ : (_ : PUnit.{1}) × Alphabet) => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun
  (ρ : PUnit.{1}) => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
  (Plot.app (H.legal_eye J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto 0 J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_send H J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›) (Plot.app (Plot.app (Card.legal_x J_3) (Plot.app (H.legal_port J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))))) (plot_proof fun (i : Obj.El ↑J_3) => (fun {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G} (H : Motor b K) {A B : K.Wire} (E : Ticket H A) (f : K.Arr A B) => ok_eye H (Budget.Good.send E.good f)) H (x_2 (ieval r_2 i)) (x_3 i))

variable (E : H.Ticket A) (f : K.Arr A B)

theorem pts_image (p : H.Point o B) :
    p ∈ H.pts (H.image E f) o ↔ ∃ a ∈ H.pts E o, H.act f a = p := by
  constructor
  · intro m
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    refine ⟨_,plays_mem E w.plays g,?_⟩
    rw [(w.plays.live E.good).act,← H.plug_send]; rfl
  · rintro ⟨_,m,rfl⟩
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    rw [(w.plays.live E.good).act,← H.plug_send]
    exact plays_mem (H.image E f) w.plays g

theorem wired (o : Obs G) :
    H.Knows o (E.full (H.eye A)) {see (H.eye B) 0 (H.send f E.x)} :=
  (Knows.of_le (E.ok_full (H.sense_eye _)) le_sup_right).send f

theorem pts_cutBy (a : H.Point o A) :
    a ∈ H.pts (H.cutBy E f) o ↔ a ∈ H.pts E o ∧ H.act f a = 0 := by
  by_cases m : a ∈ H.pts E o
  · rw [and_iff_right m]
    obtain ⟨i,w,g,rfl⟩ := mem_pts.mp m
    rw [cutBy,locked (H.wired E f o) w.plays g,(w.plays.live E.good).act,← H.plug_send,
      (w.plays.live (E.good.send f)).snap_eq_zero,Op.load_only,Op.run_see]
  · exact iff_of_false (fun k => m (pts_plus _ k)) (fun k => m k.1)

theorem dim_cutBy :
    H.dim (H.cutBy E f) = H.dim E - H.dim (H.image E f) :=
  dim_plus (H.wired E f ⊤) _

namespace Band

variable {H}
variable (U : H.Band A) (k : K.Arr A B)

def image : H.Band B := byTop (fun p => ∃ a ∈ U.pts ⊤, H.act k a = p)

def cut : H.Band A := byTop (fun a => a ∈ U.pts ⊤ ∧ H.act k a = 0)

theorem image_band : (H.band E).image k = H.band (H.image E k) :=
  byTop_eq (H.pts_image E k)
theorem cut_band : (H.band E).cut k = H.band (H.cutBy E k) :=
  byTop_eq (H.pts_cutBy E k)

theorem pts_image (p : H.Point o B) :
    p ∈ (U.image k).pts o ↔ ∃ a ∈ U.pts o, H.act k a = p := by
  obtain ⟨E,rfl⟩ := U.rep; rw [image_band]; exact H.pts_image E k p

theorem pts_cut (a : H.Point o A) :
    a ∈ (U.cut k).pts o ↔ a ∈ U.pts o ∧ H.act k a = 0 := by
  obtain ⟨E,rfl⟩ := U.rep; rw [cut_band]; exact H.pts_cutBy E k a

theorem legal_image : Legal (@image _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → K.Wire), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Band H (x i)), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → K.Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => image
    (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I A hA B hB U hU k hk => (?_ : Plot fun i => image (U i) (k i))
  obtain ⟨E,h,rfl⟩ := present hU.asLegal
  simp only [image_band]; exact Plot.app (Plot.app (legal_band I) hB) (Plot.app (Plot.app (Plot.app (Plot.app (Motor.legal_image H I) hA) hB) (Plot.app (h I) (plot_id I))) hk)

theorem legal_cut : Legal (@cut _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → K.Wire), Plot x → ∀ (x_1 : Obj.El ↑I → K.Wire), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Band H (x i)), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → K.Arr (x i) (x_1 i)), Plot x_3 → Plot fun i => cut
    (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun I A hA B hB U hU k hk => (?_ : Plot fun i => cut (U i) (k i))
  obtain ⟨E,h,rfl⟩ := present hU.asLegal
  simp only [cut_band]; exact Plot.app (Plot.app (legal_band I) hA) (Plot.app (Plot.app (Plot.app (Plot.app (legal_cutBy H I) hA) hB) (Plot.app (h I) (plot_id I))) hk)

theorem rank_length : (U.cut k).dim + (U.image k).dim = U.dim := by
  obtain ⟨E,rfl⟩ := U.rep
  rw [cut_band,image_band]
  simp [H.dim_cutBy]

/-- Lifting along images for plots, via solver for image ticket. -/
theorem lift_image {I : Probe} {A B : I → K.Wire} {U : ∀ i, H.Band (A i)}
    {f : ∀ i, K.Arr (A i) (B i)} {p : ∀ i, H.Point o (B i)}
    (hA : Legal A) (hB : Legal B) (hU : Legal U) (hf : Legal f) (hp : Legal p)
    (k : ∀ i, p i ∈ ((U i).image (f i)).pts o) :
    ∃ a : ∀ i, H.Point o (A i), Legal a ∧ ∀ i, a i ∈ (U i).pts o ∧ H.act (f i) (a i) = p i := by
  obtain ⟨E,h,rfl⟩ := present hU
  simp only [image_band,band_pts] at k
  obtain ⟨j,lj,w⟩ := legal_owned (lw := by exact fun I => hB I) (lt := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Motor.legal_image H J) (Plot.app (hA J) ‹Plot x›)) (Plot.app (hB J) ‹Plot x›))
                                                                            (Plot.app (h J) ‹Plot x›)) (Plot.app (hf J) ‹Plot x›)) (lp := by exact fun I => hp I) (ln := by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) _ _ k
    (fun _ => 0)
  have q i := (w i).2.1.plays.live (E i).good
  refine ⟨_,legal_snap (lx := by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ =>
                                   Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2)
    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app (H.legal_port J) (Plot.app (hA J) ‹Plot x›))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Op ρ.1.1.2)
    (fun ρ => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ =>
    Alphabet.Owner.socket ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) (Plot.app
    (lj J) ‹Plot x›)))) (legal_auto 0 J)))) (Plot.app (Plot.app (Card.legal_x J) (Plot.app (H.legal_port J) (Plot.app (hA J) ‹Plot x›))) (Plot.app (h J) ‹Plot x›)))) q,fun i => ⟨plays_mem (E i) (w i).2.1.plays (w i).2.2.1,?_⟩⟩
  rw [(q i).act,← H.plug_send]
  exact (w i).2.2.2
