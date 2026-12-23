import Theorem15
namespace ByPaths
open Simulation Cert
variable {C X V : Type} {H : Rel C} {D : Rel X}

/-- An ordinary kernel of the base is lifted by adding the sink and
    retaining its selected ports. The maps are inverse on kernels. -/
structure Represents (H : Rel C) (D : Rel X) (E : Host V C)
    (up : (X → Prop) → (V → Prop)) (down : (V → Prop) → (X → Prop)) : Prop where
  legal : Legal E
  simple : ∀ ⦃x y a b⦄, E x y a → E x y b → a = b
  lift : ∀ K, Ordinary D K ↔ Kernel E H (up K)
  project : ∀ K, Kernel E H K → Ordinary D (down K)
  left : ∀ K, down (up K) = K
  right : ∀ K, Kernel E H K → up (down K) = K

theorem fromReturn (hd : Loopless D) {f : Nat → C} (r : Turns (pull H f)) :
    Represents H D (paint (Edge D) f) Simulation.lift trace := by
  obtain ⟨_,pr,l,r'⟩ := bijection r hd
  refine ⟨?_,?_,fun K => (kernelMap.trans (liftIff r hd K)).symm,
    fun K h => pr K (kernelMap.mp h),l,fun K h => r' K (kernelMap.mp h)⟩
  · rintro _ _ _ ⟨_,e,_⟩
    exact (shape e).1
  · rintro _ _ _ _ ⟨_,e,rfl⟩ ⟨_,g,rfl⟩
    exact congrArg f (uniqueColour e g)

theorem fromGap (hd : Loopless D) {f : Nat → C} (r : NoReturn.Rules (pull H f)) :
    Represents H D (paint (NoReturn.E D) f) NoReturn.put NoReturn.get := by
  refine ⟨?_,?_,fun K => (kernelMap.trans (NoReturn.liftIff r hd K)).symm,
    ?_,fun _ => rfl,fun _ k => NoReturn.recover r (kernelMap.mp k)⟩
  · rintro _ _ _ ⟨_,e,_⟩; cases e <;> simp
  · rintro _ _ _ _ ⟨_,e,rfl⟩ ⟨_,g,rfl⟩
    cases e <;> cases g <;> rfl
  · intro K h
    have k := kernelMap.mp h
    apply (NoReturn.liftIff r hd _).mp
    rw [NoReturn.recover r k]
    exact k

def Nontransitive (H : Rel C) := ∃ a b c, H a b ∧ H b c ∧ ¬ H a c

theorem simulation (loopsH : ∀ a, H a a) (nt : Nontransitive H)
    (hd : Loopless D) (l : List X) (covers : ∀ x, x ∈ l) :
    ∃ (W : Type) (E : Host W C) (up : (X → Prop) → (W → Prop)) (down : (W → Prop) → (X → Prop)) (vs : List W),
      (∀ v, v ∈ vs) ∧ vs.length ≤ 4*l.length+1 ∧ Represents H D E up down := by
  obtain ⟨a,b,c,ab,bc,ac⟩ := nt
  by_cases ca : H c a
  · have r : Turns (pull H (labels a c b)) := ⟨ab,bc,ca,loopsH a,loopsH c,ac⟩
    let vs := Node.s :: (l.map Node.a ++ l.map Node.w ++ l.map Node.v ++ l.map Node.u)
    refine ⟨_,_,_,_,vs,?_,?_,fromReturn hd r⟩
    · intro v
      cases v <;> simp [vs,covers]
    · simp [vs]; omega
  · have r : NoReturn.Rules (pull H (labels c a b)) := ⟨ab,bc,ac,ca⟩
    let vs := NoReturn.P.s :: (l.map NoReturn.P.y ++ l.map NoReturn.P.x ++ l.map NoReturn.P.w)
    refine ⟨_,_,_,_,vs,?_,?_,fromGap hd r⟩
    · intro v
      cases v <;> simp [vs,covers]
    · simp [vs]; omega

#print axioms simulation
end ByPaths
