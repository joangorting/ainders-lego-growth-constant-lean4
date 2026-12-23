module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_2 : checkGFRangeFast 144 216 = true := by decide +kernel
lemma gp_shard_2 : checkGPRangeFast 136 204 = true := by decide +kernel

end LegoMu.UBCert
