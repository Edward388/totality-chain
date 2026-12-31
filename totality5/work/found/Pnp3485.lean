/-
  T330 piece 3485. found/Pnp3485 -- chain 3, step 18t-11h-20x(c5d-11a): the code of the layer list.
  The value bound of the layer list term (Pnp3483) needs the code of its result. A gate of a layer is either the gate of
  its slot (code at most the slot code, Pnp3404 cr) or the pass gate reading wire k (code 24k + 98, Pnp3479 pass_code),
  so with all slot codes at most c and wire numbers at most M it has code at most E = c + 24M + 98 (gate_code); a layer
  over S0 has |S0| gates (len_layer, layer_all) and code at most |S0| (2E + 2) + 2 (layer_code, Pnp2999 vcL_le). The
  layer modulus kAt is the default kd or an entry of ps (nthD_le, kAt_le). An entry (layer, modulus, n, t) has code at
  most 2 Lc + 2 + (2 (6K + 2) + 2 + (2 (6n + 2) + 2 + (6t + 2))) (entry_code), and the list of L entries has code at
  most L (2 Ec + 2) + 2 (gl_code).
    * gate_code, len_layer, layer_all (Pnp2547.a8 reused), layer_code, nthD_le, kAt_le, entry_code, len_gl, gl_all, gl_code.
  CIC dependence: none.
-/
import found.Pnp3479
import found.Pnp3306
import found.Pnp3090
import found.Pnp2547
import lib.Semi
namespace Found.Pnp3485
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2999 (AllLe)
open Found.Pnp3304 (lgTy slTy encLG encSl)
open Found.Pnp3306 (glTy encGL)
open Found.Pnp3404 (cr)
open LibAccTimedSlots (Slot gateAt layerAux layerOf)
open LibAccToLCGL (kAt glOf)
open LibAccPrimeList (nthD)
open LibMod (md)

def cS (s : Slot) : Nat := (cV (vc slTy (encSl s))).length

/-- **the code of one gate of a layer.** -/
theorem gate_code (l k c M : Nat) (s : Slot) (hs : cS s <= c) (hk : k <= M) :
    (cV (vc lgTy (encLG (gateAt l k s)))).length <= c + (24 * M + 98) := by
  unfold gateAt
  cases Nat.beq s.1 l
  · exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Found.Pnp3479.pass_code k))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hk) 98)) (Nat.le_add_left _ _)
  · exact Nat.le_trans (Nat.le_trans (cr (a := .nat) (b := lgTy) (encSl s)) hs) (Nat.le_add_right _ _)

theorem len_layer (l : Nat) : forall (S0 : List Slot) (k : Nat), ((layerAux l k S0).map encLG).length = S0.length
  | [], _ => rfl
  | _ :: S0, k => congrArg Nat.succ (len_layer l S0 (k + 1))

theorem layer_all (l c M : Nat) : forall (S0 : List Slot) (k : Nat), (forall s, List.Mem s S0 -> cS s <= c) ->
    k + S0.length <= M -> AllLe (vc lgTy) (c + (24 * M + 98)) ((layerAux l k S0).map encLG)
  | [], _, _, _ => True.intro
  | s :: S0, k, hs, hk =>
    ⟨gate_code l k c M s (hs s (List.Mem.head _)) (Nat.le_trans (Nat.le_add_right k _) hk),
     layer_all l c M S0 (k + 1) (fun s' h => hs s' (List.Mem.tail _ h)) (by rw [(Found.Pnp2547.a8 k S0.length).symm]; exact hk)⟩

/-- **the code of a layer.** -/
theorem layer_code (l c M : Nat) (S0 : List Slot) (hs : forall s, List.Mem s S0 -> cS s <= c) (hk : S0.length <= M) :
    (cV (vc (.list lgTy) ((layerOf S0 l).map encLG))).length <=
      S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2 := by
  have h := Found.Pnp2999.vcL_le (vc lgTy) (c + (24 * M + 98)) ((layerAux l 0 S0).map encLG)
    (layer_all l c M S0 0 hs (by rw [Nat.zero_add]; exact hk))
  rw [len_layer] at h
  exact h

theorem nthD_le (K : Nat) : forall (ps : List Nat) (i : Nat), (forall a, List.Mem a ps -> a <= K) -> nthD ps i <= K
  | [], _, _ => Nat.zero_le K
  | b :: _, 0, h => h b (List.Mem.head _)
  | _ :: l, i + 1, h => nthD_le K l i (fun a ha => h a (List.Mem.tail _ ha))

theorem kAt_le (K R kd : Nat) (ps : List Nat) (hps : forall a, List.Mem a ps -> a <= K) (hkd : kd <= K) :
    forall j : Nat, kAt R ps kd j <= K
  | 0 => hkd
  | j + 1 => by
    show (match Nat.blt (md (R + 1) j) R with | true => nthD ps (md (R + 1) j) | false => kd) <= K
    cases Nat.blt (md (R + 1) j) R
    · exact hkd
    · exact nthD_le K ps _ hps

/-- **the code of one entry of the layer list.** -/
theorem entry_code (Lc K n t : Nat) (lay : List (Ty.D lgTy)) (k : Nat) (hl : (cV (vc (.list lgTy) lay)).length <= Lc)
    (hk : k <= K) :
    (cV (vc glTy ((lay, (k, (n, t))) : Ty.D glTy))).length <=
      Lc + Lc + 2 + ((6 * K + 2) + (6 * K + 2) + 2 + ((6 * n + 2) + (6 * n + 2) + 2 + (6 * t + 2))) := by
  show (Found.Pnp4.enc (cV (vc (.list lgTy) lay)) (Found.Pnp4.enc (cV (vcN k))
    (Found.Pnp4.enc (cV (vcN n)) (cV (vcN t))))).length <= _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Pnp2999.cvN_len, Found.Pnp2999.cvN_len,
    Found.Pnp2999.cvN_len]
  have hk6 : 6 * k + 2 <= 6 * K + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hk) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hl hl) 2)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hk6 hk6) 2) _)

theorem len_gl (S0 : List Slot) (R : Nat) (ps : List Nat) (kd n t : Nat) :
    forall L : Nat, ((glOf S0 R ps kd n t L).map encGL).length = L
  | 0 => rfl
  | L + 1 => congrArg Nat.succ (len_gl S0 R ps kd n t L)

theorem gl_all (S0 : List Slot) (R : Nat) (ps : List Nat) (kd n t c M K : Nat)
    (hs : forall s, List.Mem s S0 -> cS s <= c) (hk : S0.length <= M) (hps : forall a, List.Mem a ps -> a <= K) (hkd : kd <= K) :
    forall L : Nat, AllLe (vc glTy)
      ((S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + (S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + 2 +
        ((6 * K + 2) + (6 * K + 2) + 2 + ((6 * n + 2) + (6 * n + 2) + 2 + (6 * t + 2)))) ((glOf S0 R ps kd n t L).map encGL)
  | 0 => True.intro
  | L + 1 => ⟨entry_code _ K n t _ _ (layer_code (L + 1) c M S0 hs hk) (kAt_le K R kd ps hps hkd (L + 1)),
      gl_all S0 R ps kd n t c M K hs hk hps hkd L⟩

/-- **the code of the layer list.** -/
theorem gl_code (S0 : List Slot) (R : Nat) (ps : List Nat) (kd n t c M K L : Nat)
    (hs : forall s, List.Mem s S0 -> cS s <= c) (hk : S0.length <= M) (hps : forall a, List.Mem a ps -> a <= K) (hkd : kd <= K) :
    (cV (vc (.list glTy) ((glOf S0 R ps kd n t L).map encGL))).length <=
      L * (((S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + (S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + 2 +
        ((6 * K + 2) + (6 * K + 2) + 2 + ((6 * n + 2) + (6 * n + 2) + 2 + (6 * t + 2)))) +
       ((S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + (S0.length * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + 2 +
        ((6 * K + 2) + (6 * K + 2) + 2 + ((6 * n + 2) + (6 * n + 2) + 2 + (6 * t + 2)))) + 2) + 2 := by
  have h := Found.Pnp2999.vcL_le (vc glTy) _ ((glOf S0 R ps kd n t L).map encGL) (gl_all S0 R ps kd n t c M K hs hk hps hkd L)
  rw [len_gl] at h
  exact h

end Found.Pnp3485

#print axioms Found.Pnp3485.gate_code
#print axioms Found.Pnp3485.len_layer
#print axioms Found.Pnp3485.layer_all
#print axioms Found.Pnp3485.layer_code
#print axioms Found.Pnp3485.nthD_le
#print axioms Found.Pnp3485.kAt_le
#print axioms Found.Pnp3485.entry_code
#print axioms Found.Pnp3485.len_gl
#print axioms Found.Pnp3485.gl_all
#print axioms Found.Pnp3485.gl_code
