permit(principal, action, resource)
when {
  principal.active &&
  resource.owner == principal &&
};
