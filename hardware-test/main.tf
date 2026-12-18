# The resources of this experiment: one x86-64 Linux server on Hetzner Cloud and one SSH public key.
# Only `hardware-test/run.sh` uses this (one run goes from creation to deletion).
# The provider reads the token from the environment variable HCLOUD_TOKEN (it is written neither in this definition nor in a variable).

terraform {
  required_providers {
    hcloud = {
      source  = "hetznercloud/hcloud"
      version = "~> 1.49"
    }
  }
}

provider "hcloud" {}

variable "public_key_path" {
  description = "Path of the public key of the SSH key dedicated to this experiment (the private key is never passed)"
  type        = string
}

variable "server_type" {
  description = "An x86-64 server type (cx / cpx / ccx families; the cax family is ARM64 and must not be used)"
  type        = string
  default     = "cx23"
}

variable "location" {
  type    = string
  default = "hel1"
}

variable "image" {
  type    = string
  default = "ubuntu-24.04"
}

locals {
  # The label of "the resources of this experiment". run.sh queries the API by this label to confirm
  # that none are left.
  labels = {
    experiment = "goldilocks-asm"
  }
}

resource "hcloud_ssh_key" "experiment" {
  name       = "goldilocks-asm"
  public_key = file(var.public_key_path)
  labels     = local.labels
}

resource "hcloud_server" "experiment" {
  name        = "goldilocks-asm-attestation"
  server_type = var.server_type
  location    = var.location
  image       = var.image
  ssh_keys    = [hcloud_ssh_key.experiment.id]
  labels      = local.labels
}

output "ipv4" {
  value = hcloud_server.experiment.ipv4_address
}
