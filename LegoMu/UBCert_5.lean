module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_5 : checkGFRangeFast 360 432 = true := by decide +kernel
lemma gp_shard_5 : checkGPRangeFast 340 408 = true := by decide +kernel

end LegoMu.UBCert
