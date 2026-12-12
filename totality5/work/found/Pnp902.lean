/-
  T330 piece 902. found/Pnp902 -- the greedy search with a decider correct only on a family
  closed under restriction (route (a)-3: a circuit of bounded size decides satisfiability only
  for formulas of bounded size; the greedy search queries only restrictions of the starting
  formula, so correctness on a family Q containing it and closed under fixing one variable is
  enough; Karp--Lipton with this weaker hypothesis).

  If Q phi holds, Q is closed under rs, and D is correct on Q, then every phiS phi k is in Q and
  satisfiable when phi is (sat_phiQ), so the greedy assignment satisfies phi (greedy_satQ), and the
  quantifier swap of Pnp893 holds with a candidate correct only on Q (kl_swapQ).
    * qS_mem, sat_stepQ, sat_phiQ, greedy_satQ, kl_swapQ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp890

namespace Found.Pnp902

open Found.Pnp890 (setB phiS gA Mk Mk_lo ev_phiS)

section
variable {F : Type} (rs : F -> Nat -> Bool -> F) (D : F -> Bool) (Q : F -> Prop)
  (hQ : forall psi k b, Q psi -> Q (rs psi k b))

include hQ in
theorem qS_mem (phi : F) (h : Q phi) : forall k, Q (phiS rs D phi k)
  | 0 => h
  | k + 1 => hQ _ k _ (qS_mem phi h k)

variable (ev : F -> (Nat -> Bool) -> Bool)
  (law : forall phi k b a, ev (rs phi k b) a = ev phi (setB a k b))
  (cg : forall phi (a a' : Nat -> Bool), (forall j, a j = a' j) -> ev phi a = ev phi a')

include law cg in
theorem sat_stepQ (hD1 : forall psi, Q psi -> D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, Q psi -> ev psi a = true -> D psi = true) (psi : F) (k : Nat) (hq : Q (rs psi k true))
    (hs : Exists fun a => ev psi a = true) :
    Exists fun a => ev (rs psi k (D (rs psi k true))) a = true := by
  cases e : D (rs psi k true) with
  | true => exact hD1 _ hq e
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
      rw [hD2 _ a hq this] at e
      exact Bool.noConfusion e

include hQ law cg in
theorem sat_phiQ (hD1 : forall psi, Q psi -> D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, Q psi -> ev psi a = true -> D psi = true) (phi : F) (hq : Q phi)
    (hs : Exists fun a => ev phi a = true) : forall k, Exists fun a => ev (phiS rs D phi k) a = true
  | 0 => hs
  | k + 1 => sat_stepQ rs D Q ev law cg hD1 hD2 (phiS rs D phi k) k (hQ _ k true (qS_mem rs D Q hQ phi hq k))
      (sat_phiQ hD1 hD2 phi hq hs k)

include hQ law cg in
theorem greedy_satQ (hD1 : forall psi, Q psi -> D psi = true -> Exists fun a => ev psi a = true)
    (hD2 : forall psi a, Q psi -> ev psi a = true -> D psi = true) (phi : F) (hq : Q phi) (n : Nat)
    (dep : forall a a' : Nat -> Bool, (forall j, j < n -> a j = a' j) -> ev phi a = ev phi a')
    (hs : Exists fun a => ev phi a = true) : ev phi (gA rs D phi) = true := by
  obtain ⟨a, ha⟩ := sat_phiQ rs D Q hQ ev law cg hD1 hD2 phi hq hs n
  rw [ev_phiS rs D ev law] at ha
  rw [← ha]
  exact dep _ _ (fun j hj => (Mk_lo rs D phi n a j hj).symm)

end

theorem kl_swapQ {F Y Cand : Type} (rs : F -> Nat -> Bool -> F) (ev : F -> (Nat -> Bool) -> Bool)
    (law : forall phi k b a, ev (rs phi k b) a = ev phi (setB a k b))
    (cg : forall phi (a a' : Nat -> Bool), (forall j, a j = a' j) -> ev phi a = ev phi a')
    (Q : F -> Prop) (hQ : forall psi k b, Q psi -> Q (rs psi k b)) (sem : Cand -> F -> Bool)
    (good : Exists fun c : Cand => (forall psi, Q psi -> sem c psi = true -> Exists fun a => ev psi a = true) /\
      (forall psi a, Q psi -> ev psi a = true -> sem c psi = true))
    (phi : Y -> F) (hq : forall y, Q (phi y)) (n : Nat)
    (dep : forall y (a a' : Nat -> Bool), (forall j, j < n -> a j = a' j) -> ev (phi y) a = ev (phi y) a') :
    (forall y, Exists fun a => ev (phi y) a = true) <->
      Exists fun c : Cand => forall y, ev (phi y) (gA rs (sem c) (phi y)) = true := by
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := good
    exact ⟨c, fun y => greedy_satQ rs (sem c) Q hQ ev law cg h1 h2 (phi y) (hq y) n (dep y) (h y)⟩
  · intro h y
    obtain ⟨c, hc⟩ := h
    exact ⟨_, hc y⟩

end Found.Pnp902

#print axioms Found.Pnp902.qS_mem
#print axioms Found.Pnp902.sat_stepQ
#print axioms Found.Pnp902.sat_phiQ
#print axioms Found.Pnp902.greedy_satQ
#print axioms Found.Pnp902.kl_swapQ
