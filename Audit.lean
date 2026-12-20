module

import ArithmeticalSolution
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean Audit.lean`. The examples independently state the
advertised theorem and both presentations. The final check rejects
any additional axiom in the transitive dependencies of the proof.
-/

open ArithDegrees
open OAI.TuringRigidity (oracleFunction)
open OAI.TuringRigidity.OracleJump (iterate)

example (π : ArithDegrees.Degree ≃o ArithDegrees.Degree) :
    π = OrderIso.refl ArithDegrees.Degree := ArithDegrees.rigidity π

example {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Function.Surjective d)
    (h : ∀ X Y, d X ≤ d Y ↔ ∃ n : ℕ,
      TuringReducible (oracleFunction X) (oracleFunction (iterate Y n)))
    (π : D ≃o D) : π = OrderIso.refl D :=
  ArithDegrees.rigidity_of_presentation d hd h π

example : ArithDegrees.Standard.Presents ArithDegrees.degree :=
  ArithDegrees.Standard.canonical

example {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D)
    (h : ArithDegrees.Standard.Presents d) (π : D ≃o D) : π = OrderIso.refl D :=
  ArithDegrees.Standard.rigidity D d h π

example : Cardinal.mk (ArithDegrees.Degree ≃o ArithDegrees.Degree) = 1 :=
  (ArithDegrees.Palomar.rigidity ArithDegrees.degree ArithDegrees.Standard.canonical).2

#check ArithDegrees.rigidity
#check ArithDegrees.rigidity_of_presentation
#print axioms ArithDegrees.rigidity
#print axioms ArithDegrees.rigidity_of_presentation
#print axioms ArithDegrees.Standard.canonical
#print axioms ArithDegrees.Standard.rigidity
#print axioms ArithDegrees.Palomar.exists_presentation
#print axioms ArithDegrees.Palomar.rigidity

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let goals := [``ArithDegrees.le_iff_turingReducible, ``ArithDegrees.inducedByBorel,
    ``ArithDegrees.coloring, ``ArithDegrees.Decoding.decode, ``ArithDegrees.rigidity,
    ``ArithDegrees.rigidity_of_presentation, ``ArithDegrees.Standard.canonical,
    ``ArithDegrees.Standard.rigidity, ``ArithDegrees.Palomar.exists_presentation,
    ``ArithDegrees.Palomar.rigidity]
  for name in goals do
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do
        throwError "{name} depends on unexpected axiom {dep}"
  logInfo "All ten declarations passed the transitive axiom check."
