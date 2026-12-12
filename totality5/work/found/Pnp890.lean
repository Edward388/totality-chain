/-
  T330 piece 890. found/Pnp890 -- search from decision by self-reduction (route (a)-3, the first
  step of Karp--Lipton: if a decision procedure for satisfiability is correct on every restriction,
  fixing the variables one by one with its answers gives a satisfying assignment; with decision
  circuits this turns NP inside P/poly into witness circuits).

  F is any type of formulas with a restriction rs phi k b (variable k set to b) and a value ev; the
  laws are ev (rs phi k b) a = ev phi (setB a k b) and that ev phi depends on a only pointwise.
  phiS D phi k is phi with variables 0, ..., k - 1 fixed by the greedy answers bitS D phi of D on
  the restriction to true. If D says true exactly on satisfiable formulas and phi depends only on
  its first n variables, the greedy assignment satisfies phi whenever phi is satisfiable
  (greedy_sat).
    * setB, bitS, phiS, Mk, gA; setB_ne, setB_eq, beq_of_lt, Mk_hi, Mk_lo, ev_phiS, sat_step, sat_phiS,
      greedy_sat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp10

namespace Found.Pnp890

def setB (a : Nat -> Bool) (k : Nat) (b : Bool) (j : Nat) : Bool :=
  match Nat.beq j k with
  | true => b
  | false => a j

section
variable {F : Type} (rs : F -> Nat -> Bool -> F) (D : F -> Bool)

def phiS (phi : F) : Nat -> F
  | 0 => phi
  | k + 1 => rs (phiS phi k) k (D (rs (phiS phi k) k true))

def bitS (phi : F) (k : Nat) : Bool := D (rs (phiS rs D phi k) k true)

/-- Mk k a: a with variables below k set to the greedy bits. -/
def Mk (phi : F) : Nat -> (Nat -> Bool) -> (Nat -> Bool)
  | 0, a => a
  | k + 1, a => Mk phi k (setB a k (bitS rs D phi k))

/-- The greedy assignment. -/
def gA (phi : F) (j : Nat) : Bool := bitS rs D phi j

theorem setB_ne (a : Nat -> Bool) (k j : Nat) (b : Bool) (h : Nat.beq j k = false) : setB a k b j = a j := by
  unfold setB; rw [h]

theorem setB_eq (a : Nat -> Bool) (k : Nat) (b : Bool) : setB a k b k = b := by
  unfold setB; rw [Found.Pnp10.beq_refl]

theorem beq_of_lt (j k : Nat) (h : j < k) : Nat.beq j k = false := by
  cases e : Nat.beq j k with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true e] at h; exact absurd h (Nat.lt_irrefl k)

theorem Mk_hi (phi : F) : forall (k : Nat) (a : Nat -> Bool) (j : Nat), k <= j -> Mk rs D phi k a j = a j
  | 0, _, _, _ => rfl
  | k + 1, a, j, h => by
    show Mk rs D phi k (setB a k (bitS rs D phi k)) j = a j
    rw [Mk_hi phi k _ j (Nat.le_of_succ_le h)]
    exact setB_ne a k j _ (beq_symm' k j (beq_of_lt k j h))
where
  beq_symm' (k j : Nat) (h : Nat.beq k j = false) : Nat.beq j k = false := by
    cases e : Nat.beq j k with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true e, Found.Pnp10.beq_refl] at h; exact Bool.noConfusion h

theorem Mk_lo (phi : F) : forall (k : Nat) (a : Nat -> Bool) (j : Nat), j < k -> Mk rs D phi k a j = bitS rs D phi j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, a, j, h => by
    show Mk rs D phi k (setB a k (bitS rs D phi k)) j = _
    cases Nat.lt_or_ge j k with
    | inl lt => exact Mk_lo phi k _ j lt
    | inr ge =>
      have e : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      rw [e, Mk_hi rs D phi k _ k (Nat.le_refl k), setB_eq]

variable (ev : F -> (Nat -> Bool) -> Bool)
  (law : forall phi k b a, ev (rs phi k b) a = ev phi (setB a k b))
  (cg : forall phi (a a' : Nat -> Bool), (forall j, a j = a' j) -> ev phi a = ev phi a')

include law in
theorem ev_phiS (phi : F) : forall (k : Nat) (a : Nat -> Bool), ev (phiS rs D phi k) a = ev phi (Mk rs D phi k a)
  | 0, _ => rfl
  | k + 1, a => by
    show ev (rs (phiS rs D phi k) k (bitS rs D phi k)) a = _
    rw [law, ev_phiS phi k]
    rfl

include law cg in
theorem sat_step (hD1 : forall psi, D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, ev psi a = true -> D psi = true) (psi : F) (k : Nat)
    (hs : Exists fun a => ev psi a = true) :
    Exists fun a => ev (rs psi k (D (rs psi k true))) a = true := by
  cases e : D (rs psi k true) with
  | true => exact hD1 _ e
  | false =>
    obtain ⟨a, ha⟩ := hs
    refine ⟨a, ?_⟩
    have fix : ev psi a = ev psi (setB a k (a k)) := cg psi a _ (fun j => by
      unfold setB
      cases ej : Nat.beq j k with
      | false => rfl
      | true => rw [Nat.eq_of_beq_eq_true ej])
    cases eb : a k with
    | false => rw [eb] at fix; rw [law, ← fix]; exact ha
    | true =>
      rw [eb] at fix
      have : ev (rs psi k true) a = true := by rw [law, ← fix]; exact ha
      rw [hD2 _ a this] at e
      exact Bool.noConfusion e

include law cg in
theorem sat_phiS (hD1 : forall psi, D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, ev psi a = true -> D psi = true) (phi : F) (hs : Exists fun a => ev phi a = true) :
    forall k, Exists fun a => ev (phiS rs D phi k) a = true
  | 0 => hs
  | k + 1 => sat_step rs D ev law cg hD1 hD2 (phiS rs D phi k) k (sat_phiS hD1 hD2 phi hs k)

include law cg in
theorem greedy_sat (hD1 : forall psi, D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, ev psi a = true -> D psi = true) (phi : F) (n : Nat)
    (dep : forall a a' : Nat -> Bool, (forall j, j < n -> a j = a' j) -> ev phi a = ev phi a')
    (hs : Exists fun a => ev phi a = true) : ev phi (gA rs D phi) = true := by
  obtain ⟨a, ha⟩ := sat_phiS rs D ev law cg hD1 hD2 phi hs n
  rw [ev_phiS rs D ev law] at ha
  rw [← ha]
  exact dep _ _ (fun j hj => (Mk_lo rs D phi n a j hj).symm)

end

end Found.Pnp890

#print axioms Found.Pnp890.setB_ne
#print axioms Found.Pnp890.setB_eq
#print axioms Found.Pnp890.beq_of_lt
#print axioms Found.Pnp890.Mk_hi
#print axioms Found.Pnp890.Mk_lo
#print axioms Found.Pnp890.ev_phiS
#print axioms Found.Pnp890.sat_step
#print axioms Found.Pnp890.sat_phiS
#print axioms Found.Pnp890.greedy_sat
#print axioms Found.Pnp890.Mk_hi.beq_symm'
