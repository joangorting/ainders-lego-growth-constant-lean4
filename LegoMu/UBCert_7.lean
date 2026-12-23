module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_7 : checkGFRangeFast 504 576 = true := by decide +kernel
lemma gp_shard_7 : checkGPRangeFast 476 544 = true := by decide +kernel

end LegoMu.UBCert
