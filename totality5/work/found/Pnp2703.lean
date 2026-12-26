/-
  T330 piece 2703. found/Pnp2703 -- H67 path (i), piece K6f-8: one query gadget per seed.
  The counter asks the same circuit Ch one question per seed z of a list T. chain Ch o Ef C T appends, for each
  seed in turn, the query gadget qGad of the question formulas Ef z (Pnp2697), and lists the answer wire of each
  gadget. Gadgets only append wires, so every circuit along the chain keeps the values of C as a prefix
  (accC_pre, qGad_pre, chain_pre) and earlier answer wires are not changed. If the question formulas read only
  wires of a fixed prefix C1, the answer wires carry, seed by seed, Ch at the evaluated question of that seed
  (chain_val), all answer wires lie inside the circuit (chain_lt), there is one per seed (len_chain), and the chain
  costs at most |T| (B + 1 + sizeC Ch) more than C when each question costs at most B (chain_size).
    * accC_pre, evalC_pre, qGad_pre, len_qGad, mapL_ev_ext, chain, chain_pre, len_chain, chain_lt, chain_val,
      chain_size.
  CIC dependence: none.
-/
import found.Pnp2702
namespace Found.Pnp2703
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC)
open Found.Pnp191 (asg)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)
open Found.Pnp2697 (qGad fW)
open Found.Pnp2700 (rbL)

theorem accC_pre (x : Nat -> Bool) : forall (D : Circ) (vs : List Bool), Exists fun rest => accC x vs D = vs ++ rest
  | [], vs => ⟨[], (Found.Owf125.app_nil' vs).symm⟩
  | g :: D, vs => match accC_pre x D (vs ++ [evV (rdV x vs) g]) with
    | ⟨rest, h⟩ => ⟨[evV (rdV x vs) g] ++ rest, by
        show accC x (vs ++ [evV (rdV x vs) g]) D = _
        rw [h, Found.Owf140.app_assoc']⟩

theorem evalC_pre (x : Nat -> Bool) (C D : Circ) : Exists fun rest => evalC x (C ++ D) = evalC x C ++ rest := by
  rw [Found.Pnp679.evalC_app]
  exact accC_pre x D (evalC x C)

theorem qGad_pre (x : Nat -> Bool) (C : Circ) (E : List V) (Ch : Circ) :
    Exists fun rest => evalC x (qGad C E Ch) = evalC x C ++ rest := by
  unfold qGad
  obtain ⟨r1, h1⟩ := evalC_pre x C (E ++ [fW])
  obtain ⟨r2, h2⟩ := evalC_pre x (C ++ (E ++ [fW])) (Ch.map (Found.Pnp2693.plugF (Found.Pnp2697.rhoQ C.length E.length)
    (C ++ (E ++ [fW])).length))
  exact ⟨r1 ++ r2, by rw [h2, h1, Found.Owf140.app_assoc']⟩

theorem len_qGad (C : Circ) (E : List V) (Ch : Circ) : (qGad C E Ch).length = C.length + (E.length + 1) + Ch.length := by
  unfold qGad
  rw [Found.Pnp2621.len_app', Found.Pnp2621.len_app', Found.Pnp2621.len_app', Found.Pnp2694.len_map']
  rfl

theorem mapL_ev_ext (x : Nat -> Bool) (vs ws : List Bool) : forall E : List V, rbL vs.length E ->
    mapL (evV (rdV x (vs ++ ws))) E = mapL (evV (rdV x vs)) E
  | [], _ => rfl
  | f :: E, h => by
    show evV _ f :: mapL _ E = evV _ f :: mapL _ E
    rw [Found.Pnp2696.ev_ext x vs ws f (h f (.head _)), mapL_ev_ext x vs ws E (fun f' hf' => h f' (.tail _ hf'))]

/-- One query gadget per seed; returns the circuit and the answer wires. -/
def chain (Ch : Circ) (o : Nat) (Ef : List Bool -> List V) : Circ -> List (List Bool) -> Prod Circ (List Nat)
  | C, [] => (C, [])
  | C, z :: T => ((chain Ch o Ef (qGad C (Ef z) Ch) T).1,
      (C.length + ((Ef z).length + 1) + o) :: (chain Ch o Ef (qGad C (Ef z) Ch) T).2)

section
variable (x : Nat -> Bool) (Ch : Circ) (o : Nat) (Ef : List Bool -> List V)

theorem chain_pre : forall (T : List (List Bool)) (C : Circ),
    Exists fun rest => evalC x (chain Ch o Ef C T).1 = evalC x C ++ rest
  | [], C => ⟨[], (Found.Owf125.app_nil' _).symm⟩
  | z :: T, C => by
    obtain ⟨r1, h1⟩ := qGad_pre x C (Ef z) Ch
    obtain ⟨r2, h2⟩ := chain_pre T (qGad C (Ef z) Ch)
    exact ⟨r1 ++ r2, by show evalC x (chain Ch o Ef (qGad C (Ef z) Ch) T).1 = _; rw [h2, h1, Found.Owf140.app_assoc']⟩

theorem len_chain : forall (T : List (List Bool)) (C : Circ), (chain Ch o Ef C T).2.length = T.length
  | [], _ => rfl
  | _ :: T, _ => congrArg (· + 1) (len_chain T _)

theorem chain_le : forall (T : List (List Bool)) (C : Circ), C.length ≤ (chain Ch o Ef C T).1.length
  | [], _ => Nat.le_refl _
  | z :: T, C => Nat.le_trans (by rw [len_qGad, Nat.add_assoc]; exact Nat.le_add_right _ _) (chain_le T (qGad C (Ef z) Ch))

theorem chain_lt (ho : o < Ch.length) : forall (T : List (List Bool)) (C : Circ), forall p, List.Mem p (chain Ch o Ef C T).2 ->
    p < (chain Ch o Ef C T).1.length
  | [], _, _, h => nomatch h
  | z :: T, C, p, h => by
    cases h with
    | head =>
      exact Nat.lt_of_lt_of_le (show _ < (qGad C (Ef z) Ch).length by rw [len_qGad]; exact Nat.add_lt_add_left ho _)
        (chain_le Ch o Ef T (qGad C (Ef z) Ch))
    | tail _ h' => exact chain_lt ho T (qGad C (Ef z) Ch) p h'

/-- **Each answer wire carries Ch at its seed's question.** -/
theorem chain_val (C1 : Circ) (hE : forall z, rbL C1.length (Ef z)) (ho : o < Ch.length) :
    forall (T : List (List Bool)) (C : Circ), (Exists fun rest => evalC x C = evalC x C1 ++ rest) ->
      mapL (rdW (evalC x (chain Ch o Ef C T).1)) (chain Ch o Ef C T).2 =
        mapL (fun z => rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (Ef z))) Ch) o) T
  | [], _, _ => rfl
  | z :: T, C, ⟨rest, hC⟩ => by
    have hl1 : C1.length ≤ C.length := by
      have := congrArg List.length hC
      rw [Found.Pnp2697.len_evalC, Found.Pnp2621.len_app', Found.Pnp2697.len_evalC] at this
      rw [this]; exact Nat.le_add_right _ _
    have hEz : rbL C.length (Ef z) := fun f hf => Found.Pnp2696.rb_ext _ _ hl1 f (hE z f hf)
    obtain ⟨r2, h2⟩ := chain_pre x Ch o Ef T (qGad C (Ef z) Ch)
    obtain ⟨r1, h1⟩ := qGad_pre x C (Ef z) Ch
    show rdW (evalC x (chain Ch o Ef (qGad C (Ef z) Ch) T).1) (C.length + ((Ef z).length + 1) + o) ::
        mapL _ (chain Ch o Ef (qGad C (Ef z) Ch) T).2 = _ :: _
    have hp : C.length + ((Ef z).length + 1) + o < (evalC x (qGad C (Ef z) Ch)).length := by
      rw [Found.Pnp2697.len_evalC, len_qGad]; exact Nat.add_lt_add_left ho _
    have hC1 : rbL (evalC x C1).length (Ef z) := by rw [Found.Pnp2697.len_evalC]; exact hE z
    have hh : rdW (evalC x (chain Ch o Ef (qGad C (Ef z) Ch) T).1) (C.length + ((Ef z).length + 1) + o) =
        rdW (evalC (asg (mapL (evV (rdV x (evalC x C1))) (Ef z))) Ch) o := by
      rw [h2, Found.Pnp679.nthW_app _ _ _ hp, Found.Pnp2700.qGad_eval Ch o x C (Ef z) hEz, hC,
        mapL_ev_ext x (evalC x C1) rest (Ef z) hC1]
    have ht := chain_val C1 hE ho T (qGad C (Ef z) Ch) ⟨rest ++ r1, by rw [h1, hC, Found.Owf140.app_assoc']⟩
    rw [hh]
    exact congrArg (_ :: ·) ht
end

/-- **The chain's size.** -/
theorem chain_size (Ch : Circ) (o : Nat) (Ef : List Bool -> List V) (B : Nat) (hB : forall z, sizeC (Ef z) ≤ B) :
    forall (T : List (List Bool)) (C : Circ), sizeC (chain Ch o Ef C T).1 ≤ sizeC C + T.length * (B + 1 + sizeC Ch)
  | [], C => Nat.le_add_right _ _
  | z :: T, C => by
    show sizeC (chain Ch o Ef (qGad C (Ef z) Ch) T).1 ≤ sizeC C + (T.length + 1) * (B + 1 + sizeC Ch)
    have h1 := chain_size Ch o Ef B hB T (qGad C (Ef z) Ch)
    have h2 : sizeC (qGad C (Ef z) Ch) ≤ sizeC C + (B + 1 + sizeC Ch) := by
      unfold qGad
      rw [Found.Pnp2693.size_plug, Found.Pnp2693.size_app, Found.Pnp2693.size_app]
      show sizeC C + (sizeC (Ef z) + (0 + 1 + 0)) + sizeC Ch ≤ _
      have e1 : sizeC C + (B + (0 + 1 + 0)) + sizeC Ch = sizeC C + (B + 1 + sizeC Ch) := by
        generalize sizeC C = P
        generalize sizeC Ch = Q
        lib_nat
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (hB z) _) _) _) (Nat.le_of_eq e1)
    have e : sizeC C + (T.length + 1) * (B + 1 + sizeC Ch) = sizeC C + (B + 1 + sizeC Ch) + T.length * (B + 1 + sizeC Ch) := by
      generalize B + 1 + sizeC Ch = R
      generalize sizeC C = P
      generalize T.length = Q
      lib_nat
    rw [e]
    exact Nat.le_trans h1 (Nat.add_le_add_right h2 _)

end Found.Pnp2703

#print axioms Found.Pnp2703.accC_pre
#print axioms Found.Pnp2703.evalC_pre
#print axioms Found.Pnp2703.qGad_pre
#print axioms Found.Pnp2703.len_qGad
#print axioms Found.Pnp2703.mapL_ev_ext
#print axioms Found.Pnp2703.chain_pre
#print axioms Found.Pnp2703.len_chain
#print axioms Found.Pnp2703.chain_le
#print axioms Found.Pnp2703.chain_lt
#print axioms Found.Pnp2703.chain_val
#print axioms Found.Pnp2703.chain_size
