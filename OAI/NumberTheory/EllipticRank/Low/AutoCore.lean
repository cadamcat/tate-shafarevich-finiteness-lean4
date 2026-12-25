-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Render

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

def Sends {G L} (_ : Tune G L) (P Q : Prop) := P → Q

theorem Sends.atHigh {G L} (t : Tune G L) {P Q : Prop} (p : P) (s : Sends t P Q) : Q := s p

end OAI.NumberTheory.EllipticRank.Low
end
end

/-!
## Relay inference tactic

Follows RC `legal` automation in spirit and parts of implementation
(rule attributes, local rules).
-/
















