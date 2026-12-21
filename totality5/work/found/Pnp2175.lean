/-
  T330 piece 2175. found/Pnp2175 -- the front test, the head and the rest as one program (route (a)-2,
  concrete checker H10 step (v), part (E6) F6d). MainL is the front program FrontL (Pnp2174) followed by
  the head HeadL (Pnp1971) at its end label mOH and then any list Q. From a program holding MainL at oF:
  main_front gives the front layout FrontAt with head label mOH, main_head the head at mOH, main_rest Q at
  the head's end label (the form of e_o0 in sound_accF7, Pnp2163) and main_hq an instruction at mOH.

  headL_len, inth_some, code_ne, mOH, MainL, main_front, main_head, main_rest, main_hq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2174

namespace Found.Pnp2175

set_option autoImplicit false

open Found.Pnp774 (IIns inthI)
open Found.Pnp1921 (CodeAt code_left code_right)
open Found.Pnp1929 (code_eq)
open Found.Pnp1961 (hlen)
open Found.Pnp1968 (csA)
open Found.Pnp1971 (HeadL csH)
open Found.Pnp2174 (FrontL fA front_of_code)

theorem headL_len (o k Nn W Dz T B0 s m b rI : Nat) (Ps : Nat -> List Bool) (pj : List Bool) (hD : forall r, (Ps r).length + 40 = Dz) :
    o + (HeadL o k Nn W Dz T B0 s m b rI Ps pj).length =
      o + hlen (csA (B0 + 10) (B0 + 712) W) + 44 + 199 + 24 + Dz * T + hlen (csH B0 s m b W rI pj) := by
  unfold HeadL Found.Pnp1969.HeadBL
  rw [Found.Pnp668.len_app, Found.Pnp1971.HeadAL_len, Found.Pnp668.len_app, Found.Pnp2170.copyL_len, Found.Pnp668.len_app,
    Found.Pnp2170.copyL_len, Found.Pnp668.len_app, Found.Pnp1964.ZAllL_len _ k _ _ _ _ Nn Dz T Ps hD, Found.Pnp1961.hl_len]
  generalize hlen (csA (B0 + 10) (B0 + 712) W) = a
  generalize hlen (csH B0 s m b W rI pj) = c
  generalize Dz * T = d
  lib_nat

theorem inth_some : forall (L : List IIns) (i : Nat), i < L.length -> Exists fun ins => inthI L i = some ins
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: L, i + 1, h => inth_some L i (Nat.lt_of_succ_lt_succ h)

theorem code_ne (q : List IIns) (o : Nat) (L : List IIns) (h : CodeAt q o L) (i : Nat) (hi : i < L.length) :
    Not (inthI q (o + i) = none) := fun he => by
  obtain ⟨ins, hs⟩ := inth_some L i hi
  rw [h i ins hs] at he
  cases he

def mOH (oF K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) : Nat := fA oF K s W N psK Ps Wps ps pj + 35

def MainL (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat) (Q : List IIns) :
    List IIns :=
  FrontL oF k k2 Rej K s W N psK Ps Wps ps pj ++
    (HeadL (mOH oF K s W N psK Ps Wps ps pj) k Nn W Dz T B0 s m b rI Ps pj ++ Q)

theorem front_end (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) :
    oF + (FrontL oF k k2 Rej K s W N psK Ps Wps ps pj).length = mOH oF K s W N psK Ps Wps ps pj := by
  unfold FrontL
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2174.setupL_len]
  show Found.Pnp2174.fD oF W s N pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2164.HeadAtL_len]
  show Found.Pnp2174.fHb oF W s N pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2174.hdrL_len]
  show Found.Pnp2174.fL oF K s W N psK Ps ps pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2174.lckselL_len]
  show Found.Pnp2174.fCo oF K s W N psK Ps Wps ps pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2164.DecBAtL_len, Found.Pnp668.len_app, <- Nat.add_assoc,
    Found.Pnp2164.LtCpAtL_len, Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2164.ScanAtL_len]
  show Found.Pnp2174.fB oF K s W N psK Ps Wps ps pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2174.obL_len]
  show Found.Pnp2174.fS oF K s W N psK Ps Wps ps pj + _ = _
  rw [Found.Pnp668.len_app, <- Nat.add_assoc, Found.Pnp2164.IncAt_Pnp2146L_len]
  show Found.Pnp2174.fA oF K s W N psK Ps Wps ps pj + (Found.Pnp1925.ClrsAtL _ (fun m => m + 1) 35).length = _
  unfold Found.Pnp1925.ClrsAtL
  rw [Found.Pnp1929.rep_lenC _ 1 35 (fun _ => rfl)]
  rfl

def main_front (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat)
    (Q : List IIns) (h : CodeAt q oF (MainL oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q)) :
    Found.Pnp2161.FrontAt q oF k k2 (mOH oF K s W N psK Ps Wps ps pj) Rej K s W N psK Ps Wps ps pj :=
  front_of_code q oF k k2 Rej K s W N psK Ps Wps ps pj (code_left q oF _ _ h)

theorem main_hq_rest (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat)
    (Q : List IIns) (h : CodeAt q oF (MainL oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q)) :
    CodeAt q (mOH oF K s W N psK Ps Wps ps pj) (HeadL (mOH oF K s W N psK Ps Wps ps pj) k Nn W Dz T B0 s m b rI Ps pj ++ Q) :=
  code_eq q _ _ _ (front_end oF k k2 Rej K s W N psK Ps Wps ps pj) (code_right q oF _ _ h)

theorem main_head (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat)
    (Q : List IIns) (h : CodeAt q oF (MainL oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q)) :
    CodeAt q (mOH oF K s W N psK Ps Wps ps pj) (HeadL (mOH oF K s W N psK Ps Wps ps pj) k Nn W Dz T B0 s m b rI Ps pj) :=
  code_left q _ _ _ (main_hq_rest q oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q h)

theorem main_rest (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat)
    (Q : List IIns) (hD : forall r, (Ps r).length + 40 = Dz) (h : CodeAt q oF (MainL oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q)) :
    CodeAt q (mOH oF K s W N psK Ps Wps ps pj + hlen (csA (B0 + 10) (B0 + 712) W) + 44 + 199 + 24 + Dz * T + hlen (csH B0 s m b W rI pj)) Q :=
  code_eq q _ _ _ (headL_len _ k Nn W Dz T B0 s m b rI Ps pj hD)
    (code_right q _ _ _ (main_hq_rest q oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q h))

theorem main_hq (q : List IIns) (oF k k2 Rej K s W N : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (Nn Dz T B0 m b rI : Nat)
    (Q : List IIns) (h : CodeAt q oF (MainL oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q)) :
    Not (inthI q (mOH oF K s W N psK Ps Wps ps pj) = none) := by
  have c := main_head q oF k k2 Rej K s W N psK Ps Wps ps pj Nn Dz T B0 m b rI Q h
  have l : 0 < (HeadL (mOH oF K s W N psK Ps Wps ps pj) k Nn W Dz T B0 s m b rI Ps pj).length := by
    unfold HeadL
    rw [Found.Pnp668.len_app, Found.Pnp1971.HeadAL_len]
    exact Nat.lt_of_lt_of_le (Nat.succ_pos (hlen (csA (B0 + 10) (B0 + 712) W) + 44 + 198)) (Nat.le_add_right _ _)
  exact code_ne q _ _ c 0 l

end Found.Pnp2175

#print axioms Found.Pnp2175.headL_len
#print axioms Found.Pnp2175.inth_some
#print axioms Found.Pnp2175.code_ne
#print axioms Found.Pnp2175.mOH
#print axioms Found.Pnp2175.MainL
#print axioms Found.Pnp2175.front_end
#print axioms Found.Pnp2175.main_front
#print axioms Found.Pnp2175.main_hq_rest
#print axioms Found.Pnp2175.main_head
#print axioms Found.Pnp2175.main_rest
#print axioms Found.Pnp2175.main_hq
