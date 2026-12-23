module

public import MECD.Section8Gadget

@[expose] public section

namespace MECD.Section8

/-- A convenient explicit exponential base for the order threshold. -/
def growthBase (k : ℕ) : ℕ := 32 * k

/-- The chosen base is strictly larger than one in the parameter range. -/
theorem growthBase_gt_one {k : ℕ} (hk : 3 ≤ k) : 1 < growthBase k := by
  unfold growthBase
  omega

/-- The order threshold in Remark 54. -/
def orderThreshold (k g : ℕ) : ℕ := (4 * g - 3) * gadgetOrder k g

private theorem moore_le_pow {d R : ℕ} (hd : 2 ≤ d) : moore d R ≤ d ^ (R + 1) := by
  induction R with
  | zero => simp [moore]; omega
  | succ R ih =>
      rw [show moore d (R + 1) = moore d R + d * (d - 1) ^ R by
        simp only [moore, Finset.sum_range_succ]
        ring]
      have hpow : (d - 1) ^ R ≤ d ^ R := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      have hmul := Nat.mul_le_mul_left d hpow
      have hdpow : d ^ (R + 1) = d ^ R * d := by rw [pow_succ]
      calc
        moore d R + d * (d - 1) ^ R ≤ d ^ (R + 1) + d * d ^ R := by omega
        _ = 2 * d ^ (R + 1) := by rw [hdpow]; ring
        _ ≤ d ^ (R + 2) := by
          calc
            2 * d ^ (R + 1) ≤ d * d ^ (R + 1) := Nat.mul_le_mul_right _ hd
            _ = d ^ (R + 2) := by
              calc d * (d ^ R * d) = (d ^ R * d) * d := by ring
                _ = d ^ (R + 1) * d := by rw [hdpow]
                _ = d ^ (R + 2) := by
                  simpa [Nat.add_assoc] using (pow_succ d (R + 1)).symm

private theorem pow_bound_linear (g : ℕ) : g ≤ 2 ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [pow_succ]
      have hp : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
      omega

private theorem gadgetOrder_le_pow {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    gadgetOrder k g ≤ (8 * k) ^ g := by
  have hd : 2 ≤ 2 * k := by omega
  have hm := moore_le_pow (d := 2 * k) (R := g - 1) hd
  have hR : g - 1 + 1 = g := by omega
  rw [hR] at hm
  have hkpow : k ≤ k ^ g := by
    calc
      k = k ^ 1 := by simp
      _ ≤ k ^ g := Nat.pow_le_pow_right (by omega) (by omega)
  have hgpow : g ≤ 2 ^ g := pow_bound_linear g
  have h2k : 2 ^ g ≤ k ^ g := Nat.pow_le_pow_left (by omega) _
  have hadd : k + g ≤ 2 * k ^ g := by omega
  have hmoore : moore (2 * k) (g - 1) ≤ (2 * k) ^ g := hm
  unfold gadgetOrder
  calc
    4 * moore (2 * k) (g - 1) + 2 * (k + g)
        ≤ 4 * (2 * k) ^ g + 4 * k ^ g := by omega
    _ ≤ 8 * (2 * k) ^ g := by
      have : k ^ g ≤ (2 * k) ^ g := Nat.pow_le_pow_left (by omega) _
      omega
    _ ≤ (8 * k) ^ g := by
      have hcoeff : 8 * 2 ^ g ≤ 8 ^ g := by
        have hexp : g + 3 ≤ 3 * g := by omega
        calc
          8 * 2 ^ g = 2 ^ (g + 3) := by
            calc 8 * 2 ^ g = 2 ^ 3 * 2 ^ g := by norm_num
              _ = 2 ^ (3 + g) := by rw [← pow_add]
              _ = 2 ^ (g + 3) := by rw [Nat.add_comm 3 g]
          _ ≤ 2 ^ (3 * g) := Nat.pow_le_pow_right (by omega) hexp
          _ = 8 ^ g := by norm_num [show 8 = 2 ^ 3 by norm_num, pow_mul]
      have hleft : 8 * (2 * k) ^ g = (8 * 2 ^ g) * k ^ g := by
        rw [Nat.mul_pow]
        ring
      have hright : (8 * k) ^ g = 8 ^ g * k ^ g := Nat.mul_pow _ _ _
      rw [hleft, hright]
      exact Nat.mul_le_mul_right _ hcoeff

private theorem factor_le_pow {g : ℕ} (hg : 3 ≤ g) : 4 * g ≤ 4 ^ g := by
  have hlin : g ≤ 2 ^ g := pow_bound_linear g
  have hcoeff : 4 * 2 ^ g ≤ 4 ^ g := by
    have hexp : g + 2 ≤ 2 * g := by omega
    calc
      4 * 2 ^ g = 2 ^ (g + 2) := by
        calc 4 * 2 ^ g = 2 ^ 2 * 2 ^ g := by norm_num
          _ = 2 ^ (2 + g) := by rw [← pow_add]
          _ = 2 ^ (g + 2) := by rw [Nat.add_comm 2 g]
      _ ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by omega) hexp
      _ = 4 ^ g := by norm_num [show 4 = 2 ^ 2 by norm_num, pow_mul]
  exact (Nat.mul_le_mul_left 4 hlin).trans hcoeff

/-- For `k,g ≥ 3`, the order threshold is bounded by an explicit exponential in `g`. -/
theorem orderThreshold_le_exp {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    orderThreshold k g ≤ (growthBase k) ^ g := by
  have hG := gadgetOrder_le_pow hk hg
  have hf := factor_le_pow hg
  unfold orderThreshold growthBase
  calc
    (4 * g - 3) * gadgetOrder k g ≤ (4 * g) * (8 * k) ^ g := by
      have hfg : 4 * g - 3 ≤ 4 * g := Nat.sub_le _ _
      exact Nat.mul_le_mul hfg hG
    _ ≤ 4 ^ g * (8 * k) ^ g := Nat.mul_le_mul_right _ hf
    _ = (32 * k) ^ g := by rw [← Nat.mul_pow]; congr 1; ring

/-- The threshold also has an elementary exponential lower bound. -/
theorem exp_le_orderThreshold {k g : ℕ} (hk : 3 ≤ k) (hg : 3 ≤ g) :
    2 ^ (g - 1) ≤ orderThreshold k g := by
  have hd : 2 ≤ 2 * k := by omega
  have hterm : 2 ^ (g - 2) ≤ (2 * k - 1) ^ (g - 2) :=
    Nat.pow_le_pow_left (by omega) _
  have hsum : (2 * k - 1) ^ (g - 2) ≤
      ∑ i ∈ Finset.range (g - 1), (2 * k - 1) ^ i := by
    apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    simp only [Finset.mem_range]
    omega
  have hm : 2 ^ (g - 1) ≤ moore (2 * k) (g - 1) := by
    unfold moore
    have hmul := Nat.mul_le_mul_left (2 * k) (hterm.trans hsum)
    have hbase : 2 ^ (g - 1) = 2 * 2 ^ (g - 2) := by
      rw [show g - 1 = (g - 2) + 1 by omega, pow_succ]
      ring
    rw [hbase]
    have hcoeff := Nat.mul_le_mul_right (2 ^ (g - 2)) hd
    omega
  have horder : moore (2 * k) (g - 1) ≤ gadgetOrder k g := by
    unfold gadgetOrder
    omega
  have hfactor : 1 ≤ 4 * g - 3 := by omega
  unfold orderThreshold
  calc
    2 ^ (g - 1) ≤ moore (2 * k) (g - 1) := hm
    _ ≤ gadgetOrder k g := horder
    _ ≤ (4 * g - 3) * gadgetOrder k g := by
      simpa using Nat.mul_le_mul_right (gadgetOrder k g) hfactor

/-- The threshold fits below `n` when the discrete logarithmic girth is used. -/
theorem orderThreshold_log_le {k n : ℕ} (hk : 3 ≤ k) (hn : (growthBase k) ^ 3 ≤ n) :
    3 ≤ Nat.log (growthBase k) n ∧
      orderThreshold k (Nat.log (growthBase k) n) ≤ n := by
  have hb := growthBase_gt_one hk
  have hlog : 3 ≤ Nat.log (growthBase k) n :=
    Nat.le_log_of_pow_le hb hn
  have hupper := orderThreshold_le_exp hk hlog
  constructor
  · exact hlog
  · have hn0 : n ≠ 0 := by
      exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by unfold growthBase; omega)) hn)
    exact hupper.trans (Nat.pow_log_le_self (growthBase k) hn0)

end MECD.Section8
